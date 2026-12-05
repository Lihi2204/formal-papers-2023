module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhawesh Mishra, "Prime Power Residue and
   Linear Coverings of Vector Space over $\mathbb{F}_{q}$", arXiv:2305.01856,
   https://arxiv.org/abs/2305.01856, DOI: https://doi.org/10.1016/j.ffa.2023.102199. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Submodule.LinearCovering.Basic
public import PaperLib.LinearAlgebra.Submodule.LinearCovering.FiniteField
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs

import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Linear Coverings over `ZMod q` and Hoffman–Kunze Dual Span Criterion

This module specializes the canonical linear-covering theory
(`PaperLib.LinearAlgebra.LinearCovering.{Basic,FiniteField}`) to vector spaces over `ZMod q`
and establishes the Hoffman–Kunze equivalence between dual-space span membership and common kernel
containment (Section 1.3 of `arXiv:2305.01856v1`).

## Main declarations

* `Papers.arxiv_2305_01856.linearCoveringNumber_zmod`,
  `Papers.arxiv_2305_01856.linearCoveringNumber_pi_zmod`,
  `Papers.arxiv_2305_01856.card_ge_add_one_of_isLinearCovering_zmod`: specializations of Clark's
  theorem (`Submodule.linearCoveringNumber_eq_natCard_add_one` and
  `Submodule.natCard_add_one_le_card_of_isLinearCovering`) to `ZMod q` for prime `q`.
* `Papers.arxiv_2305_01856.mem_span_range_iff_iInf_ker_le_ker`: Hoffman–Kunze functional-span
  equivalence via common kernel containment.
* `Papers.arxiv_2305_01856.not_exists_card_le_three_isLinearCovering_fin_two_zmod_three`,
  `Papers.arxiv_2305_01856.linearCoveringNumber_fin_two_rat`: sharpness witness in
  `Fin 2 → ZMod 3` and infinite-field witness over `ℚ`.

## Source correspondence

* `elsarticle-template-num.tex` (`arXiv:2305.01856v1`):
  - Section 1.3 (`\label{covering}`, lines 200–203):
    `Submodule.IsLinearCovering`, `Submodule.linearCoveringNumber`,
    `linearCoveringNumber_zmod`, `linearCoveringNumber_pi_zmod`,
    `card_ge_add_one_of_isLinearCovering_zmod`.
  - Section 1.3 (`\label{lindep}`, lines 204–207): `mem_span_range_iff_iInf_ker_le_ker`.

## Formalization Notes

None.
-/

public section

open PaperLib

namespace Papers.arxiv_2305_01856

section ZMod

variable {q : ℕ} [Fact q.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod q) V]

/-- Clark's theorem specialized to `ZMod q` for a prime `q`: any `(ZMod q)`-vector space `V` of
rank `≥ 2` has linear covering number `q + 1`. -/
theorem linearCoveringNumber_zmod (hrank : 2 ≤ Module.rank (ZMod q) V) :
    Submodule.linearCoveringNumber (ZMod q) V = q + 1 := by
  simpa [Nat.card_zmod] using Submodule.linearCoveringNumber_eq_natCard_add_one (ZMod q) V hrank

/-- The coordinate space `Fin k → ZMod q` (`2 ≤ k`, `q` prime) has linear covering number
`q + 1`. -/
theorem linearCoveringNumber_pi_zmod {k : ℕ} (hk : 2 ≤ k) :
    Submodule.linearCoveringNumber (ZMod q) (Fin k → ZMod q) = q + 1 := by
  have hfin : 2 ≤ Module.finrank (ZMod q) (Fin k → ZMod q) := by
    simpa [Module.finrank_fin_fun] using hk
  simpa [Nat.card_zmod] using
    Submodule.linearCoveringNumber_eq_natCard_add_one_of_two_le_finrank (ZMod q) (Fin k → ZMod q)
      hfin

/-- Every finite linear covering of a `(ZMod q)`-vector space (`q` prime) contains at least `q + 1`
proper subspaces. -/
theorem card_ge_add_one_of_isLinearCovering_zmod {𝒮 : Finset (Submodule (ZMod q) V)}
    (h : Submodule.IsLinearCovering (𝒮 : Set (Submodule (ZMod q) V))) :
    q + 1 ≤ 𝒮.card := by
  simpa [Nat.card_zmod] using Submodule.natCard_add_one_le_card_of_isLinearCovering h

end ZMod

section DualSpan

/-- Hoffman–Kunze functional span criterion: for a vector space `V` (of arbitrary dimension) over a
field `K`, a linear functional `g : Module.Dual K V` belongs to the `K`-span of a finite family of
linear functionals `f : ι → Module.Dual K V` if and only if the common kernel
`⨅ i, LinearMap.ker (f i)` is contained in `LinearMap.ker g`. -/
theorem mem_span_range_iff_iInf_ker_le_ker {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Finite ι] {f : ι → Module.Dual K V} {g : Module.Dual K V} :
    g ∈ Submodule.span K (Set.range f) ↔ (⨅ i, LinearMap.ker (f i)) ≤ LinearMap.ker g := by
  refine ⟨fun hg v hv ↦ ?_, mem_span_of_iInf_ker_le_ker⟩
  rw [LinearMap.mem_ker]
  refine Submodule.span_induction (fun φ hφ ↦ ?_) (by simp)
    (fun φ₁ φ₂ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun c φ _ hφ ↦ by simp [hφ]) hg
  obtain ⟨i, rfl⟩ := hφ
  exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hv i)

end DualSpan

section Witnesses

/-- Concrete infinite-field witness: the plane `Fin 2 → ℚ` over `ℚ` admits no finite linear
covering (`Submodule.linearCoveringNumber ℚ (Fin 2 → ℚ) = ⊤`). -/
theorem linearCoveringNumber_fin_two_rat :
    Submodule.linearCoveringNumber ℚ (Fin 2 → ℚ) = ⊤ :=
  Submodule.linearCoveringNumber_eq_top_of_infinite ℚ (Fin 2 → ℚ)

/-- Sharpness witness in `Fin 2 → ZMod 3`: no collection of `≤ 3` proper subspaces can cover
`Fin 2 → ZMod 3`. -/
theorem not_exists_card_le_three_isLinearCovering_fin_two_zmod_three :
    ¬ ∃ 𝒮 : Finset (Submodule (ZMod 3) (Fin 2 → ZMod 3)),
      𝒮.card ≤ 3 ∧
        Submodule.IsLinearCovering (𝒮 : Set (Submodule (ZMod 3) (Fin 2 → ZMod 3))) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rintro ⟨𝒮, hle, hcov⟩
  have hge := card_ge_add_one_of_isLinearCovering_zmod hcov
  omega

end Witnesses

end Papers.arxiv_2305_01856
