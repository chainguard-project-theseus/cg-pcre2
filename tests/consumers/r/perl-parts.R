## tests/consumers/r/perl-parts.R: the filter run.sh applies to R's
## tests/reg-tests-1*.R (README.md). Usage:
##
##   R --vanilla --no-echo -f perl-parts.R --args SCRIPT RECORDS
##
## Parses SCRIPT and evaluates its top-level expressions in order, each on
## its own (an error is caught, so the rest still runs; R's own check
## stops at the first). For every expression whose source names a `perl`
## argument (`perl = TRUE`, `perl = perl`, ...), the PCRE path, it writes
## one record to RECORDS:
##
##   <script>:<line> <TAB> ok|error <TAB> what it printed, warned and messaged
##
## with newlines and tabs escaped, so run.sh can compare the records of a
## run on the system libpcre2-8 with those of a run on cg-pcre2's, id by id.
## The other expressions run for their side effects (the definitions the
## perl ones use) and print nothing. The last record is "END", so a run
## that died early shows.
##
## Everything here lives in a function's frame: the expressions run in the
## global environment and may redefine any name there, and may close
## connections, so each record is appended on its own.
local({
    args <- commandArgs(trailingOnly = TRUE)
    stopifnot(length(args) == 2L)
    script <- args[[1L]]
    records <- args[[2L]]
    cat("", file = records)
    put <- function(...) cat(..., "\n", file = records, sep = "", append = TRUE)
    exprs <- parse(script, keep.source = TRUE)
    refs <- attr(exprs, "srcref")
    name <- basename(script)
    esc <- function(s) gsub("\t", "\\t", gsub("\n", "\\n",
        gsub("\\", "\\\\", s, fixed = TRUE), fixed = TRUE), fixed = TRUE)
    set.seed(1)
    n <- 0L
    for (i in seq_along(exprs)) {
        src <- paste(as.character(refs[[i]]), collapse = "\n")
        perl <- grepl("\\bperl\\s*=", src)
        status <- "ok"
        notes <- character()
        out <- tryCatch(
            withCallingHandlers(
                capture.output({
                    v <- withVisible(eval(exprs[[i]], envir = globalenv()))
                    if (v$visible) print(v$value)
                }),
                warning = function(w) {
                    notes <<- c(notes, paste("Warning:", conditionMessage(w)))
                    invokeRestart("muffleWarning")
                },
                message = function(m) {
                    notes <<- c(notes, paste("Message:", conditionMessage(m)))
                    invokeRestart("muffleMessage")
                }),
            error = function(e) {
                status <<- "error"
                paste("Error:", conditionMessage(e))
            })
        if (perl) {
            n <- n + 1L
            put(name, ":", refs[[i]][[1L]], "\t", status, "\t",
                esc(paste(c(out, notes), collapse = "\n")))
        }
    }
    put("END")
    cat(name, ": ", length(exprs), " expressions, ", n,
        " with a perl argument\n", sep = "")
})
