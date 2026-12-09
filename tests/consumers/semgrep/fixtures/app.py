# FIXME: the password below is a test value
import subprocess
import sqlite3
from time import sleep

password = "hunter22"
API_KEY = 'abcd1234'
tmp_value = 1
tmpdir = "/tmp/x"
other = 2


def handler(req):
    # XXX this needs review
    eval(req.body)
    exec("print(1)")
    compile("x", "f", "exec")
    print(req)
    subprocess.call(["ls", "-l"])
    subprocess.run("true", shell=True)
    cur = sqlite3.connect(":memory:").cursor()
    cur.execute("SELECT * FROM users WHERE id = ?", (1,))
    cur.execute("insert into t values (1)")
    cur.execute("  delete from t where x = 2")
    sleep(5)
    sleep(1500)
    return None


def other_function(a, b):
    return a + b
