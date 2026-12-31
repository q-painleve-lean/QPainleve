# QPainleve public Lake cache

The Worker serves only public QPainleve archives and revision maps. Its source
and the publisher adapt Mei at 194ce439 (incremental publisher from #587).
Keep the Standard bucket private and use the Workers Free plan. A disabled or
missing ENABLED value returns 503 without accessing R2. Never bind Mei here.

## Publication

A completed successful push CI on main triggers an independent workflow.
It restores only the exact GitHub Actions bundle for that SHA. No PR code
runs in the publisher. A missing bundle or a refused reservation leaves CI
unaffected. GitHub concurrency may replace a waiting run during bursts.
Con-Ron and nightly verification are unchanged. A new map can precede
nightly verification. On a divergence disable readers and publication.

1. With publication disabled, verify the bucket is empty, with no multipart
   uploads or other writers. Set QPAINLEVE_R2_BUCKET_ENDPOINT to the bucket
   S3 URL ending in /qpainleve-cache. Store the dedicated bucket-scoped
   Object Read & Write credential as QPAINLEVE_R2_KEY (ID, colon, secret).
   Keep the shared Lake service endpoint variables unset.
2. Run the budget workflow on main with initialize-empty once and inspect
   the result. Never reinitialize a populated bucket or clear a stale lock
   without reconciling actual writes. No automatic deletion or refund.
3. Set QPAINLEVE_R2_GUARDS_READY to 1 after the tests and budget checks.
   Observe a successful publication. Only then enable the reader with the
   text variable ENABLED=true. Verify anonymous retrieval from a clean
   checkout before setting QPAINLEVE_R2_READ=1 on the downstream fix hosts.
4. To stop, unset the two GitHub/host flags and set ENABLED=false. Retain
   the bucket, ledger and catalog. Inspect any in-flight run separately.

## Interrupted uploads

Transient HTTP errors on archive creation get at most one retry per object
and eight per job, reserved within the daily PUT limit. Both attempts use
conditional creation. Control writes and uncertain transports are never retried.

Keep the publisher and budget jobs in the same concurrency group, with
one writer and a publisher timeout of at most 30 minutes. After 45 minutes
from the ledger's R2 Last-Modified timestamp, the next successful main CI
publication can recover an `incremental:` reservation. An earlier run stops
without writing. There is no background timer.

For an older, untyped reservation, first use the budget workflow's `inspect`
operation. Confirm the failed job was publishing a bundle, all writers
have exited and there is no inventory or initialization in progress. Set
the repository variable `QPAINLEVE_R2_RECOVER_ACTIVE` to that exact active
ID. Remove it after the first recovery. Never change the ledger by hand.

Recovery charges up to 100 listing pages, one multipart listing and two
conditional ledger writes. It retains all previous byte reservations and
checks the inventory against the committed catalog. Pending multipart
uploads, missing or resized catalog entries and unaccounted bytes require
inspection. An archive outside the catalog is reused only after checking
its content against the current bundle. Check the new revision map on the
public reader and confirm `active` is null with `inspect` after publication.

## Budget

The guard reserves up to 8,000,000,000 cumulative bytes and 20,000 PUTs
per UTC day. Each request causes at most one R2 read. Budget inspections,
other writers and other buckets are outside this guard. Review aggregate
usage before resuming Mei. These limits cannot guarantee a zero bill.

## Local checks

Run `node --test infra/qpainleve-cache-reader/worker.test.mjs` and
`python3 -B -m unittest discover -s scripts -p 'test_qpainleve*.py'`.
