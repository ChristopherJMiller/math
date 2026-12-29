import Theorems.Subspace
import ErasureProof

open ErasureBridge ErasureCheck ErasureEntropy

theorem projective_23 : ErasureBridge.ProjectiveStatement := by
  intro ε hε
  exact Theorems.schmidt_subspace_numberField (K := ℚ) (n := 2) (by decide)
    places (fun _ => arch) (fun _ => loc) (fun _ => arch_li) (fun _ _ => loc_li) hε

theorem collatz_erasure : CollatzStatement.AllWidths :=
  direct_statement (erasure_from_subspace (to_integer projective_23))

#print axioms Theorems.schmidt_subspace_numberField
#print axioms projective_23
#print axioms collatz_erasure
#print CollatzStatement.AllWidths
