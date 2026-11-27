module

import Solution
import BinaryFourier.Lattice
import Lean.Util.CollectAxioms

/-! Print and check the transitive axiom dependencies of the two submitted
theorems, the lattice equivalences and all visible exported project declarations.
The command runs after elaboration and contributes no proof terms. -/

#print axioms BinaryFourier.theorem_1
#print axioms BinaryFourier.theorem_6
#print axioms BinaryFourier.synthesis_lattice_iff
#print axioms BinaryFourier.young_lattice_iff

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    if `BinaryFourier |>.isPrefixOf name then
      for axName in ← collectAxioms name do
        unless allowed.contains axName do
          throwError "unpermitted axiom {axName} in {name}"
      count := count + 1
  if count == 0 then throwError "no BinaryFourier declarations found"
  logInfo m!"Audited {count} BinaryFourier declarations. Permitted axioms: {allowed}."
