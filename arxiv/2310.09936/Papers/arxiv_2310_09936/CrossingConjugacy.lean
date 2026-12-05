module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Fernanda Torres, "A
   nonautonomous $C^r-$topological equivalence involving contractions and unbounded
   nonlinearities", arXiv:2310.09936v1, https://arxiv.org/abs/2310.09936. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09936.Defs
public import Papers.arxiv_2310_09936.FlowExtension
public import Papers.arxiv_2310_09936.YFlowBounds
public import Papers.arxiv_2310_09936.CrossingMaps
import Papers.arxiv_2310_09936.CrossingZeroLip
import Papers.arxiv_2310_09936.FlowConjugacy
import Papers.arxiv_2310_09936.FlowConjugacyNonlin

/-!
# Half-Line Solution Mapping for Crossing Maps `crossH` and `crossG`

This module instantiates `flowConj_maps_lin_to_nonlin` and `flowConj_maps_nonlin_to_lin` on the
crossing homeomorphisms `crossH` and `crossG` for Álvaro Castañeda and Fernanda Torres, *A
nonautonomous $C^r-$topological equivalence involving contractions and unbounded nonlinearities*
(`arXiv:2310.09936v1`), using only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_09936.crossH_mapsSolutions`: `crossH` maps linear to nonlinear solutions.
* `Papers.arxiv_2310_09936.crossG_mapsSolutions`: `crossG` maps nonlinear to linear solutions.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_09936

/-- `crossH` maps solutions of `x' = A(t) x` on `ℝ⁺` to solutions of `y' = A(t) y + f₀(t, y)`. -/
theorem crossH_mapsSolutions {n : ℕ} {A : ℝ → LinOp n} {f₀ : ℝ → Vec n → Vec n}
    {M α ε δ γ₀ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f₀ γ₀)
    (hf0 : ∀ u : ℝ, 0 ≤ u → f₀ u 0 = 0) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδ0 : 0 < δ) (hδα : δ < α) (hm : 1 ≤ m) :
    MapsSolutions A (fun _ _ ↦ 0) f₀ (crossH A f₀ α ε δ m) :=
  flowConj_maps_lin_to_nonlin hA hP2 hα hε
    (fun s x ↦ crossH_phiExt hA hP2 hf0 hα hε hphi hδ0 hδα hm s 0 x)
    (fun x₀ ↦ crossH_lipschitz_at hA hP2 hf0 hα hε hphi hδ0 hδα hm x₀)

/-- `crossG` maps solutions of `y' = A(t) y + f₀(t, y)` on `ℝ⁺` to solutions of `x' = A(t) x`. -/
theorem crossG_mapsSolutions {n : ℕ} {A : ℝ → LinOp n} {f₀ : ℝ → Vec n → Vec n}
    {M α ε δ γ₀ K_ext : ℝ} {m : ℕ}
    (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f₀ γ₀)
    (hf0 : ∀ u : ℝ, 0 ≤ u → f₀ u 0 = 0) (hα : 0 < α) (hε : 0 < ε)
    (hphi : ∀ s r : ℝ, r ≤ s → ‖phiExt A α ε s r‖ ≤ K_ext * Real.exp (-α * (s - r)))
    (hδα : δ < α) (hm : 1 ≤ m)
    (hδm : 0 < δ - K_ext * γ₀ * ((max M α - δ) / (α - δ)) ^ (1 / (2 * (m : ℝ)))) :
    MapsSolutions A f₀ (fun _ _ ↦ 0) (crossG A f₀ α ε δ m) :=
  flowConj_maps_nonlin_to_lin hA hP2 hα hε
    (fun s y ↦ crossG_yFlow hA hP2 hf0 hα hε hphi hδα hm hδm s 0 y)
    (fun y₀ ↦ crossG_lipschitz_at hA hP2 hf0 hα hε hphi hδα hm hδm y₀)

end Papers.arxiv_2310_09936

end
