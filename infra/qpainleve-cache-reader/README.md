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

The guard reserves up to 8,000,000,000 cumulative bytes and 20,000 PUTs
per UTC day. Each request causes at most one R2 read. Budget inspections,
other writers and other buckets are outside this guard. Review aggregate
usage before resuming Mei. These limits cannot guarantee a zero bill.

## Local checks

Run `node --test infra/qpainleve-cache-reader/worker.test.mjs` and
`python3 -B -m unittest discover -s scripts -p 'test_qpainleve*.py'`.
