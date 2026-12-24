# CLAUDE.md

On lefford, start every long computation with `batch` in front, for example `nohup batch sh run.sh > run.log 2>&1 &`. It runs the job at low priority as nathan, in the same folder and environment. Leave jobs that are already running alone. See what's running with `systemd-cgls -u batch.slice`.
