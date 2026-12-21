# Usage and supported table layout: references/field-checks.md
function trim(s) { sub(/^ +/, "", s); sub(/ +$/, "", s); return s }
function fail(msg) { print msg > "/dev/stderr"; bad = 1 }
BEGIN {
  FS = "[|]"
  n = split("Satisfied Partial Missing Unverified Deferred", labels, " ")
  for (i = 1; i <= n; i++) valid[labels[i]] = 1
  if (ARGC != 3) exit 2
}
/^ *[|]/ {
  id = trim($2)
  if (id !~ /^S[0-9]/) next
  if (id !~ /^S[0-9]+$/) { fail("expected one literal ID: " id); next }
  if (FILENAME == ARGV[2]) { covered[id] = 1; next }
  obj = trim($3); verdict = trim($4)
  if (seen[id]++) fail("duplicate story: " id)
  if (obj !~ /^O[0-9]+$/ || !(verdict in valid)) fail("invalid row: " id)
  count[obj,verdict]++; count["Total",verdict]++; rows[obj]++; rows["Total"]++
}
END {
  if (!rows["Total"]) fail("no story rows")
  for (id in seen) if (!(id in covered)) fail("missing crosswalk: " id)
  for (id in covered) if (!(id in seen)) fail("unknown story: " id)
  if (bad) exit 1
  print "Objective Satisfied Partial Missing Unverified Deferred Total"
  for (obj in rows) {
    printf "%s", obj
    for (i = 1; i <= n; i++) printf " %d", count[obj,labels[i]]
    print " " rows[obj]
  }
}
