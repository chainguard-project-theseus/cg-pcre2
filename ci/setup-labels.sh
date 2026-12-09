#!/usr/bin/env bash
# ci/setup-labels.sh — Create the labels cg-pcre2 uses that do not exist
# yet: the "upstream issue" label and the labels that request its
# on-request checks.
# Run after repo creation, and after adding an on-request check:
#   bash ci/setup-labels.sh [OWNER/REPO]
# Create only: a label that exists keeps its color and description, so
# re-running it changes nothing. A failure to list or create a label fails
# the script.

set -euo pipefail
REPO="${1:-$(gh repo view --json nameWithOwner -q .nameWithOwner)}"

# The on-request checks (`when: {requested: true}` in .chainguard/ci/*.yaml)
# run when a pull request carries their label, and GitHub only offers
# labels that exist. Each word here is CHECK, for the label ci/run:CHECK,
# or FILE/CHECK where the repository already has that form
# (ci/run:conformance/differential-arm64). ci/on-request-test.sh fails
# when a requested check has no word here, or a word names no requested
# check.
RUN_LABELS="fuzz fuzz-diff fuzz-abi bench consumers differential conformance/differential-arm64 miri-tree melange"

existing=$(gh label list --repo "$REPO" --limit 1000 --json name --jq '.[].name')

# create NAME COLOR DESCRIPTION: create the label unless it exists.
create() {
  if grep -qxF -- "$1" <<< "$existing"; then
    echo "exists: $1"
    return
  fi
  gh label create "$1" --repo "$REPO" --color "$2" --description "$3"
  echo "created: $1"
}

create "upstream issue" "d93f0b" "Tracks a bug we found in upstream PCRE2, not in cg-pcre2"
for label in $RUN_LABELS; do
  create "ci/run:$label" "1d76db" "Run the on-request ${label#*/} check"
done
