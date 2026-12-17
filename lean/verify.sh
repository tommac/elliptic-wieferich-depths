#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake env lean --version
lake build
report=$(lake env lean Audit.lean) || { printf '%s\n' "$report"; exit 1; }
printf '%s\n' "$report"
printf '%s\n' "$report" | awk '
  /^.FrameLaw\./ {
    if ($1 in checked) { print "Duplicate declaration", $1; exit 1 }
    checked[$1]=1
    count++
    if ($0 ~ / does not depend on any axioms$/) next
    if ($0 !~ / depends on axioms: \[.*\]$/) exit 1
    sub(/^.* depends on axioms: \[/, "")
    sub(/\]$/, "")
    n=split($0, deps, ", ")
    for (i=1; i<=n; i++) {
      if (deps[i] != "propext" && deps[i] != "Classical.choice" && deps[i] != "Quot.sound") {
        print "Unexpected axiom", deps[i]
        exit 1
      }
    }
  }
  END {
    if (count != 7) { print "Expected 7 declarations, got", count; exit 1 }
  }'
lake env leanchecker -v FrameLaw
echo "Build, axiom audit and kernel replay completed."
