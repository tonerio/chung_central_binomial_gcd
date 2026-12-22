module

import all Chung.Definitions
import all Chung.Lucas
import all Chung.Cover
import all Chung.Interior
import all Chung.Band
import all Chung.Family
import all Chung.Arithmetic
import all Chung.SharpThree
import all Chung.Count
import all Chung.Even
import all Chung.Exact
import all Chung.Five
import all Chung.Gaps
import all Chung.Ordinary
import all Chung.Packets
import all Chung
import all Solution
meta import Lean

#print axioms Chung.gcdCoprimeBand_odd_family
#print axioms Chung.gcdCoprimeBand_odd_infinite
#print axioms Chung.not_gcdCoprimeBand_odd
#print axioms Chung.cubic_logarithmic_count
#print axioms Chung.sharp_bounded_gaps
#print axioms Chung.logarithmic_count
#print axioms Chung.every_cadence
#print axioms Chung.gcdCoprimeBand_five_infinite
#print axioms Chung.five_seed
#print axioms Chung.gcdCoprimeBand_exact
#print axioms Chung.gcdCoprimeBand_even_infinite
#print axioms Chung.binary_equality
#print axioms Chung.gcdCoprimeBand_equality_infinite
#print axioms Chung.no_eventual_multiplier
#print axioms Chung.no_real_multiplier

set_option maxHeartbeats 0 in
open Lean in
run_cmd do
  let env ← getEnv
  let permitted : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let isProjectModule (m : Name) : Bool := (`Chung).isPrefixOf m || m == `Solution
  for m in env.header.moduleNames do
    if isProjectModule m && !env.header.imports.any (fun i => i.module == m && i.importAll) then
      throwError "scripts/Audit.lean must `import all {m}`"
  let mut audited : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless isProjectModule m do continue
    for c in data.constNames do
      let used ← collectAxioms c
      let extra := used.filter fun ax => !permitted.contains ax
      unless extra.isEmpty do
        throwError "{c} (module {m}) depends on {extra} outside {permitted}"
      audited := audited + 1
  if audited == 0 then
    throwError "no project declarations were found to audit"
  logInfo m!"Checked {audited} declarations against {permitted}"
