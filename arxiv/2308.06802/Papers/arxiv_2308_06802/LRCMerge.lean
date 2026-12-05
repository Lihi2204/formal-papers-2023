module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangliang Kong, "Locally Repairable
   Convertible Codes With Optimal Access Costs", arXiv:2308.06802,
   https://arxiv.org/abs/2308.06802, DOI: https://doi.org/10.1109/tit.2024.3435346. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06802.LRCConversionMatrix

/-!
# Locally Repairable Convertible Code Constructions in the Merge Regime

This module formalizes Tamo–Barg good-polynomial constructions of merge-regime locally repairable
convertible codes (LRCCs) with optimal read and write access costs, together with genuine-carrier
counterexamples refuting the literal prose final-length formula `n^F = (k + l^F)(r + 1)`, under
standard Lean axioms:

* Block-value union `lrcBlockUnion`, annihilator-weighted bivariate polynomial merge map
  `lrcPolyMergeMap` and linear isomorphism `lrcPolyMergeEquiv`, column multipliers
  `lrcFinalMultiplier`, and message-to-polynomial equivalence `lrcMessagePolyEquiv`.
* Tamo–Barg linear encoded codes `lrcTamoBargEncoded` and `lrcFinalCode`, Construction III
  (`lrcConstructionIII`) for `l^I = l^F = l`, and its optimal linear LRCC property, exact write and
  read access costs (`l * (r + 1)` and `ζ * l * r`), and optimal LRCC access cost
  (`lrcConstructionIII_isOptimalLRCC_and_costs`, `lrcConstructionIII_hasOptimalLRCCAccessCost`).
* Construction IV (`lrcConstructionIV`) for `l^F ≤ l^I` with unaccessed parity blocks `b`, and its
  optimal linear LRCC property, exact write and read access costs (`lF * (r + 1)` and
  `ζ * lF * r`), and optimal LRCC access cost (`lrcConstructionIV_isOptimalLRCC_and_costs`,
  `lrcConstructionIV_hasOptimalLRCCAccessCost`).
* Genuine-carrier counterexamples (`erratum_section_3_no_lrc_of_literal_nF` and
  `erratum_section_3_zmod_19_counterexample`) showing that no `(n^F, ζ * (k * r), r)`-LRC exists
  at the literal prose length `n^F = (k + l^F)(r + 1)` whenever `1 ≤ r` and `l^F < (ζ - 1) * k`.

## Main declarations

* `Papers.arxiv_2308_06802.lrcBlockUnion`,
  `Papers.arxiv_2308_06802.comp_annihilatorPoly_sdiff_mul_mem_goodPolySubmodule`,
  `Papers.arxiv_2308_06802.lrcPolyMergeMap`, `Papers.arxiv_2308_06802.lrcFinalMultiplier`,
  `Papers.arxiv_2308_06802.mul_eval_lrcPolyMergeMap_eq_eval`,
  `Papers.arxiv_2308_06802.injective_lrcPolyMergeMap`,
  `Papers.arxiv_2308_06802.lrcMessagePolyEquiv`, `Papers.arxiv_2308_06802.lrcPolyMergeEquiv`,
  `Papers.arxiv_2308_06802.range_tamoBargEvalLinearMap_comp_lrcPolyMergeMap`: block-value union,
  annihilator-weighted polynomial merge isomorphism, and Tamo–Barg code range equality.
* `Papers.arxiv_2308_06802.lrcTamoBargEncoded`, `Papers.arxiv_2308_06802.lrcFinalCode`,
  `Papers.arxiv_2308_06802.lrcConstructionIII`,
  `Papers.arxiv_2308_06802.lrcConstructionIII_isOptimalLRCC_and_costs`,
  `Papers.arxiv_2308_06802.lrcConstructionIII_hasOptimalLRCCAccessCost`: Construction III for
  `l^I = l^F = l`, exact write and read access costs, and optimal LRCC access cost.
* `Papers.arxiv_2308_06802.lrcConstructionIV`,
  `Papers.arxiv_2308_06802.lrcConstructionIV_isOptimalLRCC_and_costs`,
  `Papers.arxiv_2308_06802.lrcConstructionIV_hasOptimalLRCCAccessCost`: Construction IV for
  `l^F ≤ l^I`, exact write and read access costs, and optimal LRCC access cost.
* `Papers.arxiv_2308_06802.erratum_section_3_no_lrc_of_literal_nF`,
  `Papers.arxiv_2308_06802.erratum_section_3_zmod_19_counterexample`: counterexamples to the
  literal prose formula `n^F = (k + l^F)(r + 1)` over arbitrary nontrivial finite alphabets and over
  `ZMod 19`.

## Source correspondence

* Xiangliang Kong, *Locally repairable convertible codes with optimal access costs*,
  `arXiv:2308.06802` (`main.tex`):
  `\label{rmk3-1}`, `\label{thm5}`.

## Formalization Notes

* **Final code length formula in Section III (`main.tex:524, 730, 760, 808, 1032`)**: the prose
  writes `n^F = (k + l^F)(r + 1)` instead of `n^F = (ζ * k + l^F)(r + 1)`, which is the actual
  cardinality of the final evaluation locus `(⋃_{s=1}^ζ A_s) ∪ C` defined in `(\ref{cons3-2})`
  (and matches `((2 * k + l)(r + 1), ...)` in `\label{rmk3-1}`). Whenever `1 ≤ r` and
  `l^F < (ζ - 1) * k` (in particular whenever `2 ≤ ζ`, `1 ≤ k`, and `l^F < k`), the LRC product
  rate bound rules out any `(n^F, ζ * (k * r), r)`-LRC of length `n^F = (k + l^F)(r + 1)` over any
  nontrivial finite alphabet (`erratum_section_3_no_lrc_of_literal_nF`), as instantiated at
  `q = 19, ζ = 2, r = 2, k = 2, l^I = l^F = 1` (`erratum_section_3_zmod_19_counterexample`). Using
  the locus cardinality `n^F = (ζ * k + l^F)(r + 1)` of `(\ref{cons3-2})` yields
  `lrcConstructionIII_isOptimalLRCC_and_costs` and `lrcConstructionIV_isOptimalLRCC_and_costs`.
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2308_06802

open Polynomial TauCeti InformationTheory
open scoped Matrix

/-! ### Block-value union, polynomial merge map, and linear isomorphism -/

section MergeMap

section MessageEquiv

variable {F : Type*} [Field F]

/-- Linear equivalence `goodPolySubmodule g k r ≃ₗ[F] (Fin (k * r) → F)` identifying a polynomial
`∑ (s, t) : Fin r × Fin k, v (s, t) • (X ^ s * g ^ t)` with its flattened message vector
`m (t * r + s) = v (s, t)`. -/
noncomputable def lrcMessagePolyEquiv {g : F[X]} {r : ℕ} (hg : g.natDegree = r + 1) (k : ℕ) :
    goodPolySubmodule g k r ≃ₗ[F] (Fin (k * r) → F) :=
  (goodPolyBasis hg k).repr.trans <|
    (Finsupp.linearEquivFunOnFinite F F (Fin r × Fin k)).trans <|
      LinearEquiv.funCongrLeft F F
        (finProdFinEquiv.symm.trans (Equiv.prodComm (Fin k) (Fin r)))

/-- Explicit composition formula for `lrcMessagePolyEquiv`. -/
theorem lrcMessagePolyEquiv_def {g : F[X]} {r : ℕ} (hg : g.natDegree = r + 1) (k : ℕ) :
    lrcMessagePolyEquiv hg k =
      (goodPolyBasis hg k).repr.trans
        ((Finsupp.linearEquivFunOnFinite F F (Fin r × Fin k)).trans
          (LinearEquiv.funCongrLeft F F
            (finProdFinEquiv.symm.trans (Equiv.prodComm (Fin k) (Fin r))))) := (rfl)

@[simp, grind =]
theorem coe_goodPolyBasis_repr_lrcMessagePolyEquiv_symm {g : F[X]} {r : ℕ}
    (hg : g.natDegree = r + 1) (k : ℕ) (m : Fin (k * r) → F) (p : Fin r × Fin k) :
    (goodPolyBasis hg k).repr ((lrcMessagePolyEquiv hg k).symm m) p =
      m (finProdFinEquiv (p.2, p.1)) := by
  simp [lrcMessagePolyEquiv_def]; rfl

/-- Pointwise evaluation formula `f_m(x) = ∑ (s, t) : Fin r × Fin k, m (t * r + s) * x^s * g(x)^t`
for the message polynomial `(lrcMessagePolyEquiv hg k).symm m`. -/
@[grind =]
theorem eval_lrcMessagePolyEquiv_symm {g : F[X]} {r : ℕ} (hg : g.natDegree = r + 1) (k : ℕ)
    (m : Fin (k * r) → F) (x : F) :
    ((lrcMessagePolyEquiv hg k).symm m).1.eval x =
      ∑ p : Fin r × Fin k,
        m (finProdFinEquiv (p.2, p.1)) * (x ^ (p.1 : ℕ) * (g.eval x) ^ (p.2 : ℕ)) := by
  rw [← goodPolyBasis_repr_dotProduct_goodPolyEvalVec hg k ((lrcMessagePolyEquiv hg k).symm m).2 x,
    Subtype.coe_eta]
  simp [dotProduct]

end MessageEquiv

variable {F : Type*} [Field F] [DecidableEq F]

/-- Union `G = ⋃ s : Fin ζ, G_s` of the `g`-block values across all `ζ` block families
`a : Fin ζ → Fin k → Fin (r + 1) → F`. -/
def lrcBlockUnion {ζ k r : ℕ} (g : F[X]) (a : Fin ζ → Fin k → Fin (r + 1) → F) : Finset F :=
  mdsLocusUnion fun s ↦ lrcBlockVal g (a s)

/-- Explicit `mdsLocusUnion` formula for `lrcBlockUnion`. -/
theorem lrcBlockUnion_def {ζ k r : ℕ} (g : F[X]) (a : Fin ζ → Fin k → Fin (r + 1) → F) :
    lrcBlockUnion g a = mdsLocusUnion fun s ↦ lrcBlockVal g (a s) := (rfl)

private lemma injective_uncurry_lrcBlockVal {ζ k r : ℕ} {g : F[X]} (hg : g.natDegree = r + 1)
    {a : Fin ζ → Fin k → Fin (r + 1) → F} (ha : ∀ s i, Function.Injective (a s i))
    (hA : Pairwise fun p₁ p₂ : Fin ζ × Fin k ↦
      Disjoint (Finset.univ.image (a p₁.1 p₁.2)) (Finset.univ.image (a p₂.1 p₂.2)))
    (hga : ∀ s i j, g.eval (a s i j) = g.eval (a s i 0)) :
    Function.Injective (fun p : Fin ζ × Fin k ↦ lrcBlockVal g (a p.1) p.2) := by
  have hinj := injective_lrcBlockVal (a := fun p : Fin ζ × Fin k ↦ a p.1 p.2) hg
    (fun p ↦ ha p.1 p.2) hA (fun p j ↦ hga p.1 p.2 j)
  have heq : (fun p : Fin ζ × Fin k ↦ lrcBlockVal g (a p.1) p.2) =
      lrcBlockVal g (fun p : Fin ζ × Fin k ↦ a p.1 p.2) := by ext p; simp
  exact heq ▸ hinj

private lemma injective_lrcBlockVal_slice {ζ k r : ℕ} {g : F[X]} (hg : g.natDegree = r + 1)
    {a : Fin ζ → Fin k → Fin (r + 1) → F} (ha : ∀ s i, Function.Injective (a s i))
    (hA : Pairwise fun p₁ p₂ : Fin ζ × Fin k ↦
      Disjoint (Finset.univ.image (a p₁.1 p₁.2)) (Finset.univ.image (a p₂.1 p₂.2)))
    (hga : ∀ s i j, g.eval (a s i j) = g.eval (a s i 0)) (s : Fin ζ) :
    Function.Injective (lrcBlockVal g (a s)) := fun i₁ i₂ heq ↦ by
  have hp : (s, i₁) = (s, i₂) := injective_uncurry_lrcBlockVal hg ha hA hga heq
  exact (Prod.mk.inj hp).2

private lemma pairwiseDisjoint_image_lrcBlockVal {ζ k r : ℕ} {g : F[X]}
    (hg : g.natDegree = r + 1) {a : Fin ζ → Fin k → Fin (r + 1) → F}
    (ha : ∀ s i, Function.Injective (a s i))
    (hA : Pairwise fun p₁ p₂ : Fin ζ × Fin k ↦
      Disjoint (Finset.univ.image (a p₁.1 p₁.2)) (Finset.univ.image (a p₂.1 p₂.2)))
    (hga : ∀ s i j, g.eval (a s i j) = g.eval (a s i 0)) :
    Pairwise fun s₁ s₂ : Fin ζ ↦
      Disjoint (Finset.univ.image (lrcBlockVal g (a s₁)))
        (Finset.univ.image (lrcBlockVal g (a s₂))) := fun s₁ s₂ hne ↦
  Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
    obtain ⟨i₁, -, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨i₂, -, heq⟩ := Finset.mem_image.mp hx₂
    have hp : (s₁, i₁) = (s₂, i₂) := injective_uncurry_lrcBlockVal hg ha hA hga heq.symm
    exact hne (Prod.mk.inj hp).1

private lemma sdiff_lrcBlockUnion_eq_biUnion_erase {ζ k r : ℕ} {g : F[X]}
    (hg : g.natDegree = r + 1) {a : Fin ζ → Fin k → Fin (r + 1) → F}
    (ha : ∀ s i, Function.Injective (a s i))
    (hA : Pairwise fun p₁ p₂ : Fin ζ × Fin k ↦
      Disjoint (Finset.univ.image (a p₁.1 p₁.2)) (Finset.univ.image (a p₂.1 p₂.2)))
    (hga : ∀ s i j, g.eval (a s i j) = g.eval (a s i 0)) (s : Fin ζ) :
    lrcBlockUnion g a \ Finset.univ.image (lrcBlockVal g (a s)) =
      (Finset.univ.erase s).biUnion fun s' ↦ Finset.univ.image (lrcBlockVal g (a s')) := by
  have hdisj := pairwiseDisjoint_image_lrcBlockVal hg ha hA hga
  ext x
  simp only [lrcBlockUnion_def, mdsLocusUnion_def, Finset.mem_sdiff, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_erase]
  exact ⟨fun ⟨⟨s', hs'⟩, hns⟩ ↦ ⟨s', ⟨fun hss ↦ hns (hss ▸ hs'), trivial⟩, hs'⟩,
    fun ⟨s', ⟨hss, _⟩, hs'⟩ ↦ ⟨⟨s', hs'⟩, fun hs ↦ Finset.disjoint_left.mp (hdisj hss) hs' hs⟩⟩

section WithNeZero

variable {ζ k l r : ℕ} [NeZero ζ] {g : F[X]}
  {a : Fin ζ → Fin k → Fin (r + 1) → F} {c : Fin l → Fin (r + 1) → F}

/-- Multiplying any `p ∈ goodPolySubmodule g k r` by `(h_{G \ G_s} ∘ g)` lands in
`goodPolySubmodule g (ζ * k) r` because `#(G \ G_s) = (ζ - 1) * k`. -/
theorem comp_annihilatorPoly_sdiff_mul_mem_goodPolySubmodule (hg : g.natDegree = r + 1)
    (ha : ∀ s i, Function.Injective (a s i))
    (hA : Pairwise fun p₁ p₂ : Fin ζ × Fin k ↦
      Disjoint (Finset.univ.image (a p₁.1 p₁.2)) (Finset.univ.image (a p₂.1 p₂.2)))
    (hga : ∀ s i j, g.eval (a s i j) = g.eval (a s i 0))
    (s : Fin ζ) (p : goodPolySubmodule g k r) :
    (annihilatorPoly (lrcBlockUnion g a \ Finset.univ.image (lrcBlockVal g (a s)))).comp g * p.1 ∈
      goodPolySubmodule g (ζ * k) r := by
  have hdisj := pairwiseDisjoint_image_lrcBlockVal hg ha hA hga
  have hcard : (lrcBlockUnion g a \ Finset.univ.image (lrcBlockVal g (a s))).card =
      (ζ - 1) * k := by
    rw [sdiff_lrcBlockUnion_eq_biUnion_erase hg ha hA hga s, Finset.card_biUnion]
    · simp [Finset.card_image_of_injective _ (injective_lrcBlockVal_slice hg ha hA hga _)]
    · exact fun _ _ _ _ hne ↦ hdisj hne
  have hζ : 1 ≤ ζ := Nat.pos_of_ne_zero (NeZero.ne ζ)
  have hsum : (ζ - 1) * k + k = ζ * k := by
    simpa [Nat.sub_mul, one_mul] using Nat.sub_add_cancel (Nat.le_mul_of_pos_left k hζ)
  rw [← hsum]
  exact comp_mul_mem_goodPolySubmodule (by rw [natDegree_annihilatorPoly, hcard]) p.2

/-- Polynomial merge linear map
`T : (Fin ζ → goodPolySubmodule g k r) →ₗ[F] goodPolySubmodule g (ζ * k) r` sending
`(f_0, ..., f_{ζ - 1})` to `∑ s, (h_{G \ G_s} ∘ g) * M_s(f_s)` with `M_0 = 1`. -/
noncomputable def lrcPolyMergeMap (hg : g.natDegree = r + 1)
    (ha : ∀ s i, Function.Injective (a s i))
    (hA : Pairwise fun p₁ p₂ : Fin ζ × Fin k ↦
      Disjoint (Finset.univ.image (a p₁.1 p₁.2)) (Finset.univ.image (a p₂.1 p₂.2)))
    (hga : ∀ s i j, g.eval (a s i j) = g.eval (a s i 0))
    (M : Fin ζ → Matrix (Fin r × Fin k) (Fin r × Fin k) F) :
    (Fin ζ → goodPolySubmodule g k r) →ₗ[F] goodPolySubmodule g (ζ * k) r where
  toFun f := ∑ s : Fin ζ,
    ⟨(annihilatorPoly (lrcBlockUnion g a \ Finset.univ.image (lrcBlockVal g (a s)))).comp g *
      (lrcPolyTransform hg (if s = 0 then 1 else M s) (f s)).1,
      comp_annihilatorPoly_sdiff_mul_mem_goodPolySubmodule hg ha hA hga s _⟩
  map_add' _ _ := by ext1; simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by ext1; simp [Finset.smul_sum]

/-- Explicit linear-map formula for `lrcPolyMergeMap`. -/
theorem lrcPolyMergeMap_def (hg : g.natDegree = r + 1)
    (ha : ∀ s i, Function.Injective (a s i))
    (hA : Pairwise fun p₁ p₂ : Fin ζ × Fin k ↦
      Disjoint (Finset.univ.image (a p₁.1 p₁.2)) (Finset.univ.image (a p₂.1 p₂.2)))
    (hga : ∀ s i j, g.eval (a s i j) = g.eval (a s i 0))
    (M : Fin ζ → Matrix (Fin r × Fin k) (Fin r × Fin k) F)
    (f : Fin ζ → goodPolySubmodule g k r) :
    (lrcPolyMergeMap hg ha hA hga M f).1 =
      ∑ s : Fin ζ,
        (annihilatorPoly (lrcBlockUnion g a \ Finset.univ.image (lrcBlockVal g (a s)))).comp g *
          (lrcPolyTransform hg (if s = 0 then 1 else M s) (f s)).1 := by
  simp [lrcPolyMergeMap]

/-- Column-multiplier unit vector `u` on
`(Fin ζ × Fin k × Fin (r + 1)) ⊕ (Fin l × Fin (r + 1))` equal to
`θ_{s, i}⁻¹ * h_{G \ G_s}(g(A_{s, i}))⁻¹` on `Sum.inl (s, i, j)` and `1` on `Sum.inr q`. -/
noncomputable def lrcFinalMultiplier (g : F[X])
    (a : Fin ζ → Fin k → Fin (r + 1) → F) (c : Fin l → Fin (r + 1) → F) :
    (Fin ζ × Fin k × Fin (r + 1)) ⊕ (Fin l × Fin (r + 1)) → Fˣ
  | Sum.inl (s, i, _) =>
      (Units.mk0 (lrcNodalRatio g (a 0) (a s) c i) (lrcNodalRatio_ne_zero g (a 0) (a s) c i))⁻¹ *
        (Units.mk0
          ((annihilatorPoly (lrcBlockUnion g a \ Finset.univ.image (lrcBlockVal g (a s)))).eval
            (lrcBlockVal g (a s) i))
          (eval_annihilatorPoly_ne_zero_of_notMem (Finset.notMem_sdiff_of_mem_right
            (Finset.mem_image_of_mem (lrcBlockVal g (a s)) (Finset.mem_univ i)))))⁻¹
  | Sum.inr _ => 1

/-- Explicit piecewise formula for `lrcFinalMultiplier`. -/
theorem lrcFinalMultiplier_def (g : F[X])
    (a : Fin ζ → Fin k → Fin (r + 1) → F) (c : Fin l → Fin (r + 1) → F)
    (p : (Fin ζ × Fin k × Fin (r + 1)) ⊕ (Fin l × Fin (r + 1))) :
    lrcFinalMultiplier g a c p =
      match p with
      | Sum.inl (s, i, _) =>
          (Units.mk0 (lrcNodalRatio g (a 0) (a s) c i)
            (lrcNodalRatio_ne_zero g (a 0) (a s) c i))⁻¹ *
            (Units.mk0
              ((annihilatorPoly (lrcBlockUnion g a \ Finset.univ.image (lrcBlockVal g (a s)))).eval
                (lrcBlockVal g (a s) i))
              (eval_annihilatorPoly_ne_zero_of_notMem (Finset.notMem_sdiff_of_mem_right
                (Finset.mem_image_of_mem (lrcBlockVal g (a s)) (Finset.mem_univ i)))))⁻¹
      | Sum.inr _ => 1 := (rfl)

@[simp, grind =]
theorem coe_lrcFinalMultiplier_inl (g : F[X])
    (a : Fin ζ → Fin k → Fin (r + 1) → F) (c : Fin l → Fin (r + 1) → F)
    (s : Fin ζ) (i : Fin k) (j : Fin (r + 1)) :
    (lrcFinalMultiplier g a c (Sum.inl (s, i, j)) : F) =
      (lrcNodalRatio g (a 0) (a s) c i)⁻¹ *
        ((annihilatorPoly (lrcBlockUnion g a \ Finset.univ.image (lrcBlockVal g (a s)))).eval
          (lrcBlockVal g (a s) i))⁻¹ := by
  simp [lrcFinalMultiplier_def]

@[simp, grind =]
theorem coe_lrcFinalMultiplier_inr (g : F[X])
    (a : Fin ζ → Fin k → Fin (r + 1) → F) (c : Fin l → Fin (r + 1) → F)
    (q : Fin l × Fin (r + 1)) :
    (lrcFinalMultiplier g a c (Sum.inr q) : F) = 1 := (rfl)

private lemma lrcEffConversionMatrix
    {M : Fin ζ → Matrix (Fin r × Fin k) (Fin r × Fin k) F}
    (hM : ∀ s : Fin ζ, s ≠ 0 → IsLRCConversionMatrix g (a 0) (a s) c (M s)) (s : Fin ζ) :
    IsLRCConversionMatrix g (a 0) (a s) c (if s = 0 then 1 else M s) := by
  by_cases hs : s = 0
  · subst hs; simp
  · simpa [hs] using hM s hs

/-- Nodal reconstruction identity: at `a s i j`, multiplying `(lrcPolyMergeMap ... f)` by
`lrcFinalMultiplier` recovers `(f s).1.eval (a 0 i j)`. -/
theorem mul_eval_lrcPolyMergeMap_eq_eval (hg : g.natDegree = r + 1)
    (ha : ∀ s i, Function.Injective (a s i))
    (hA : Pairwise fun p₁ p₂ : Fin ζ × Fin k ↦
      Disjoint (Finset.univ.image (a p₁.1 p₁.2)) (Finset.univ.image (a p₂.1 p₂.2)))
    (hga : ∀ s i j, g.eval (a s i j) = g.eval (a s i 0))
    {M : Fin ζ → Matrix (Fin r × Fin k) (Fin r × Fin k) F}
    (hM : ∀ s : Fin ζ, s ≠ 0 → IsLRCConversionMatrix g (a 0) (a s) c (M s))
    (f : Fin ζ → goodPolySubmodule g k r) (s : Fin ζ) (i : Fin k) (j : Fin (r + 1)) :
    (lrcFinalMultiplier g a c (Sum.inl (s, i, j)) : F) *
        (lrcPolyMergeMap hg ha hA hga M f).1.eval (a s i j) = (f s).1.eval (a 0 i j) := by
  obtain ⟨hM₁, -⟩ := isLRCConversionMatrix_iff.mp (lrcEffConversionMatrix hM s)
  rw [lrcPolyMergeMap_def, ← Polynomial.coe_evalRingHom, map_sum, Finset.sum_eq_single s]
  · simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_comp, hga s i j,
      ← lrcBlockVal_apply, eval_lrcPolyTransform, hM₁ i j, dotProduct_smul, smul_eq_mul,
      goodPolyBasis_repr_dotProduct_goodPolyEvalVec hg k (f s).2, coe_lrcFinalMultiplier_inl]
    have hθ := lrcNodalRatio_ne_zero g (a 0) (a s) c i
    have hh :
        (annihilatorPoly (lrcBlockUnion g a \ Finset.univ.image (lrcBlockVal g (a s)))).eval
          (lrcBlockVal g (a s) i) ≠ 0 :=
      eval_annihilatorPoly_ne_zero_of_notMem (Finset.notMem_sdiff_of_mem_right
        (Finset.mem_image_of_mem (lrcBlockVal g (a s)) (Finset.mem_univ i)))
    field_simp [hθ, hh]
  · intro s' _ hss
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_comp, hga s i j,
      ← lrcBlockVal_apply]
    have hmem : lrcBlockVal g (a s) i ∈
        lrcBlockUnion g a \ Finset.univ.image (lrcBlockVal g (a s')) := by
      rw [sdiff_lrcBlockUnion_eq_biUnion_erase hg ha hA hga s']
      exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_erase.mpr ⟨hss.symm, Finset.mem_univ s⟩,
        Finset.mem_image_of_mem (lrcBlockVal g (a s)) (Finset.mem_univ i)⟩
    rw [eval_annihilatorPoly_eq_zero_iff.mpr hmem, zero_mul]
  · intro hs; exact (hs (Finset.mem_univ s)).elim

/-- `lrcPolyMergeMap` is injective because each `f s ∈ goodPolySubmodule g k r` is uniquely
determined by its evaluations at the `k * r` punctured points `a 0 i j.castSucc`. -/
theorem injective_lrcPolyMergeMap (hg : g.natDegree = r + 1)
    (ha : ∀ s i, Function.Injective (a s i))
    (hA : Pairwise fun p₁ p₂ : Fin ζ × Fin k ↦
      Disjoint (Finset.univ.image (a p₁.1 p₁.2)) (Finset.univ.image (a p₂.1 p₂.2)))
    (hga : ∀ s i j, g.eval (a s i j) = g.eval (a s i 0))
    {M : Fin ζ → Matrix (Fin r × Fin k) (Fin r × Fin k) F}
    (hM : ∀ s : Fin ζ, s ≠ 0 → IsLRCConversionMatrix g (a 0) (a s) c (M s)) :
    Function.Injective (lrcPolyMergeMap hg ha hA hga M) := by
  let aTilde₀ : Fin k → Fin r → F := fun i j₀ ↦ a 0 i j₀.castSucc
  have haT₀ : ∀ i, Function.Injective (aTilde₀ i) :=
    fun i _ _ h ↦ Fin.castSucc_inj.mp (ha 0 i h)
  have hg₀ : Function.Injective (lrcBlockVal g (a 0)) :=
    injective_lrcBlockVal_slice hg ha hA hga 0
  have hga₀ : ∀ i j₀, g.eval (aTilde₀ i j₀) = lrcBlockVal g (a 0) i :=
    fun i j₀ ↦ by rw [lrcBlockVal_apply]; exact hga 0 i j₀.castSucc
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_goodPolyEvalMatrix haT₀ hg₀ hga₀)
  rw [injective_iff_map_eq_zero]; intro f hf0; ext s : 1
  apply (goodPolyBasis hg k).repr.injective
  apply (Finsupp.linearEquivFunOnFinite F F (Fin r × Fin k)).injective
  rw [Pi.zero_apply, map_zero, map_zero]
  let v : Fin r × Fin k → F := ⇑((goodPolyBasis hg k).repr (f s))
  have hvm : v ᵥ* goodPolyEvalMatrix g k r aTilde₀ = 0 := by
    ext ⟨j₀, i⟩
    simp only [Matrix.vecMul, goodPolyEvalMatrix_apply, Pi.zero_apply, aTilde₀]
    rw [goodPolyBasis_repr_dotProduct_goodPolyEvalVec hg k (f s).2,
      ← mul_eval_lrcPolyMergeMap_eq_eval hg ha hA hga hM f s i j₀.castSucc,
      hf0, Submodule.coe_zero, Polynomial.eval_zero, mul_zero]
  calc (Finsupp.linearEquivFunOnFinite F F (Fin r × Fin k)) ((goodPolyBasis hg k).repr (f s))
      = v := rfl
    _ = v ᵥ* 1 := (Matrix.vecMul_one v).symm
    _ = v ᵥ* (goodPolyEvalMatrix g k r aTilde₀ * (goodPolyEvalMatrix g k r aTilde₀)⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ hdet]
    _ = (v ᵥ* goodPolyEvalMatrix g k r aTilde₀) ᵥ* (goodPolyEvalMatrix g k r aTilde₀)⁻¹ :=
        (Matrix.vecMul_vecMul _ _ _).symm
    _ = 0 := by rw [hvm, Matrix.zero_vecMul]

/-- Linear isomorphism `(Fin ζ → goodPolySubmodule g k r) ≃ₗ[F] goodPolySubmodule g (ζ * k) r`
upgrading `lrcPolyMergeMap`. -/
noncomputable def lrcPolyMergeEquiv (hg : g.natDegree = r + 1)
    (ha : ∀ s i, Function.Injective (a s i))
    (hA : Pairwise fun p₁ p₂ : Fin ζ × Fin k ↦
      Disjoint (Finset.univ.image (a p₁.1 p₁.2)) (Finset.univ.image (a p₂.1 p₂.2)))
    (hga : ∀ s i j, g.eval (a s i j) = g.eval (a s i 0))
    {M : Fin ζ → Matrix (Fin r × Fin k) (Fin r × Fin k) F}
    (hM : ∀ s : Fin ζ, s ≠ 0 → IsLRCConversionMatrix g (a 0) (a s) c (M s)) :
    (Fin ζ → goodPolySubmodule g k r) ≃ₗ[F] goodPolySubmodule g (ζ * k) r := by
  let e₁ : (Fin (ζ * (k * r)) → F) ≃ₗ[F] (Fin ζ → goodPolySubmodule g k r) :=
    (mdsMergeSliceLinearEquiv (k * r) ζ).trans
      (LinearEquiv.piCongrRight fun _ ↦ (lrcMessagePolyEquiv hg k).symm)
  let e₂ : goodPolySubmodule g (ζ * k) r ≃ₗ[F] (Fin (ζ * (k * r)) → F) :=
    (lrcMessagePolyEquiv hg (ζ * k)).trans
      (LinearEquiv.funCongrLeft F F (finCongr (Nat.mul_assoc ζ k r).symm))
  let L : Module.End F (Fin (ζ * (k * r)) → F) :=
    e₂.toLinearMap ∘ₗ (lrcPolyMergeMap hg ha hA hga M ∘ₗ e₁.toLinearMap)
  have hL_inj : Function.Injective L :=
    e₂.injective.comp ((injective_lrcPolyMergeMap hg ha hA hga hM).comp e₁.injective)
  have hL_surj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hL_inj
  refine LinearEquiv.ofBijective (lrcPolyMergeMap hg ha hA hga M)
    ⟨injective_lrcPolyMergeMap hg ha hA hga hM, ?_⟩
  intro y; obtain ⟨v, hv⟩ := hL_surj (e₂ y); exact ⟨e₁ v, e₂.injective hv⟩

@[simp]
theorem lrcPolyMergeEquiv_apply (hg : g.natDegree = r + 1)
    (ha : ∀ s i, Function.Injective (a s i))
    (hA : Pairwise fun p₁ p₂ : Fin ζ × Fin k ↦
      Disjoint (Finset.univ.image (a p₁.1 p₁.2)) (Finset.univ.image (a p₂.1 p₂.2)))
    (hga : ∀ s i j, g.eval (a s i j) = g.eval (a s i 0))
    {M : Fin ζ → Matrix (Fin r × Fin k) (Fin r × Fin k) F}
    (hM : ∀ s : Fin ζ, s ≠ 0 → IsLRCConversionMatrix g (a 0) (a s) c (M s))
    (f : Fin ζ → goodPolySubmodule g k r) :
    lrcPolyMergeEquiv (c := c) hg ha hA hga hM f = lrcPolyMergeMap hg ha hA hga M f := (rfl)

/-- Because `lrcPolyMergeMap` is surjective onto `goodPolySubmodule g (ζ * k) r`, the final code
defined by evaluating `u_α * T(f_0, ..., f_{ζ - 1})(α)` equals the full weighted Tamo–Barg code. -/
theorem range_tamoBargEvalLinearMap_comp_lrcPolyMergeMap (hg : g.natDegree = r + 1)
    (ha : ∀ s i, Function.Injective (a s i))
    (hA : Pairwise fun p₁ p₂ : Fin ζ × Fin k ↦
      Disjoint (Finset.univ.image (a p₁.1 p₁.2)) (Finset.univ.image (a p₂.1 p₂.2)))
    (hga : ∀ s i j, g.eval (a s i j) = g.eval (a s i 0))
    {M : Fin ζ → Matrix (Fin r × Fin k) (Fin r × Fin k) F}
    (hM : ∀ s : Fin ζ, s ≠ 0 → IsLRCConversionMatrix g (a 0) (a s) c (M s)) :
    LinearMap.range
        (tamoBargEvalLinearMap
          (Sum.elim (fun p : Fin ζ × Fin k × Fin (r + 1) ↦ a p.1 p.2.1 p.2.2)
            (fun q : Fin l × Fin (r + 1) ↦ c q.1 q.2))
          (lrcFinalMultiplier g a c) g (ζ * k) r ∘ₗ lrcPolyMergeMap hg ha hA hga M) =
      tamoBargCode
        (Sum.elim (fun p : Fin ζ × Fin k × Fin (r + 1) ↦ a p.1 p.2.1 p.2.2)
          (fun q : Fin l × Fin (r + 1) ↦ c q.1 q.2))
        (lrcFinalMultiplier g a c) g (ζ * k) r := by
  have hsurj : Function.Surjective (lrcPolyMergeMap hg ha hA hga M) :=
    (lrcPolyMergeEquiv (c := c) hg ha hA hga hM).surjective
  rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr hsurj, Submodule.map_top, tamoBargCode_def]

end WithNeZero

end MergeMap

/-! ### Constructions III and IV and optimal LRCC access costs -/

section ConstructionsIIIAndIV

private noncomputable def unmapUnivLRC {α β : Type*} [Fintype α] (e : α ↪ β)
    (u : (Finset.univ.map e : Finset β)) : α := (Finset.mem_map.mp u.2).choose

private lemma apply_unmapUnivLRC {α β : Type*} [Fintype α] (e : α ↪ β)
    (u : (Finset.univ.map e : Finset β)) : e (unmapUnivLRC e u) = u.1 :=
  (Finset.mem_map.mp u.2).choose_spec.2

private lemma injective_unmapUnivLRC {α β : Type*} [Fintype α] (e : α ↪ β) :
    Function.Injective (unmapUnivLRC e) :=
  fun u₁ u₂ h ↦ Subtype.ext (by rw [← apply_unmapUnivLRC e u₁, ← apply_unmapUnivLRC e u₂, h])

@[simp]
private lemma unmapUnivLRC_mk {α β : Type*} [Fintype α] (e : α ↪ β) (a : α) :
    unmapUnivLRC e ⟨e a, Finset.mem_map_of_mem e (Finset.mem_univ a)⟩ = a :=
  e.injective (apply_unmapUnivLRC e _)

private def lrcPuncturedParityEmb (k l r : ℕ) :
    Fin l × Fin r ↪ (Fin k × Fin (r + 1)) ⊕ (Fin l × Fin (r + 1)) where
  toFun q := Sum.inr (q.1, q.2.castSucc)
  inj' q₁ q₂ h := by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (Sum.inr.inj h)
    exact Prod.ext h₁ (Fin.castSucc_inj.mp h₂)

private lemma injective_of_block_equiv {F ι κ : Type*} [DecidableEq F] {r : ℕ}
    {blk : κ → Fin (r + 1) → F} (hblk_inj : ∀ t, Function.Injective (blk t))
    (hblk_disj : Pairwise fun t₁ t₂ : κ ↦
      Disjoint (Finset.univ.image (blk t₁)) (Finset.univ.image (blk t₂)))
    (e : ι ≃ κ × Fin (r + 1)) {α : ι → F} (hα_eq : ∀ x, α x = blk (e x).1 (e x).2) :
    Function.Injective α := by
  intro x₁ x₂ h; rw [hα_eq, hα_eq] at h
  apply e.injective
  by_cases ht : (e x₁).1 = (e x₂).1
  · rw [ht] at h; exact Prod.ext ht (hblk_inj (e x₂).1 h)
  · exact (Finset.disjoint_left.mp (hblk_disj ht)
      (Finset.mem_image_of_mem _ (Finset.mem_univ (e x₁).2))
      (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ (e x₂).2))).elim

private lemma isOptimalLinearLRC_tamoBargCode_of_block_equiv {F ι κ : Type*} [Field F]
    [DecidableEq F] [Fintype ι] [Fintype κ] {K r : ℕ} (hK : 1 ≤ K) (hr : 1 ≤ r)
    (hKm : K ≤ Fintype.card κ) {g : F[X]} (hg : g.natDegree = r + 1)
    {blk : κ → Fin (r + 1) → F} (hblk_inj : ∀ t, Function.Injective (blk t))
    (hblk_disj : Pairwise fun t₁ t₂ : κ ↦
      Disjoint (Finset.univ.image (blk t₁)) (Finset.univ.image (blk t₂)))
    (hblk_const : ∀ t j, g.eval (blk t j) = g.eval (blk t 0))
    (e : ι ≃ κ × Fin (r + 1)) {α : ι → F} (hα_eq : ∀ x, α x = blk (e x).1 (e x).2)
    (v : ι → Fˣ) :
    IsOptimalLinearLRC (tamoBargCode α v g K r) (K * r) r := by
  let eκ : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  have hgB : IsGoodPoly (fun t ↦ Finset.univ.image (blk (eκ t))) r g :=
    isGoodPoly_of_block_tuples hg (fun t ↦ hblk_inj (eκ t))
      (fun _ _ hne ↦ hblk_disj (eκ.injective.ne hne)) (fun t j ↦ hblk_const (eκ t) j)
  have hα : Function.Injective α := injective_of_block_equiv hblk_inj hblk_disj e hα_eq
  have hcov : ∀ idx : ι, ∃ t : Fin (Fintype.card κ), α idx ∈ Finset.univ.image (blk (eκ t)) :=
    fun idx ↦ ⟨eκ.symm (e idx).1, by
      rw [hα_eq, eκ.apply_symm_apply]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ (e idx).2)⟩
  have hcard : Fintype.card ι = Fintype.card κ * (r + 1) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]
  exact isOptimalLinearLRC_tamoBargCode hK hr hKm hgB hα hcov hcard v

private lemma pairwiseDisjoint_sumElim_blocks {F κ₁ κ₂ : Type*} [DecidableEq F] {r : ℕ}
    {b₁ : κ₁ → Fin (r + 1) → F} {b₂ : κ₂ → Fin (r + 1) → F}
    (h₁ : Pairwise fun t₁ t₂ ↦ Disjoint (Finset.univ.image (b₁ t₁)) (Finset.univ.image (b₁ t₂)))
    (h₂ : Pairwise fun s₁ s₂ ↦ Disjoint (Finset.univ.image (b₂ s₁)) (Finset.univ.image (b₂ s₂)))
    (h₁₂ : ∀ t s, Disjoint (Finset.univ.image (b₁ t)) (Finset.univ.image (b₂ s))) :
    Pairwise fun p₁ p₂ : κ₁ ⊕ κ₂ ↦
      Disjoint (Finset.univ.image (Sum.elim b₁ b₂ p₁)) (Finset.univ.image (Sum.elim b₁ b₂ p₂)) := by
  rintro (t₁ | s₁) (t₂ | s₂) hne
  · exact h₁ (fun h ↦ hne (congrArg Sum.inl h))
  · exact h₁₂ t₁ s₂
  · exact (h₁₂ t₂ s₁).symm
  · exact h₂ (fun h ↦ hne (congrArg Sum.inr h))

private lemma goodPolyEvalVec_eq_sum_single_block {F : Type*} [Field F] [DecidableEq F]
    {g : F[X]} {r : ℕ} (M : ℕ) {v : Fin r → F} (hv : Function.Injective v) {x : F}
    (hgv : ∀ j₀ : Fin r, g.eval (v j₀) = g.eval x) :
    goodPolyEvalVec g M r x =
      ∑ j₀ : Fin r,
        ((annihilatorPoly ((Finset.univ.image v).erase (v j₀))).eval x /
          (annihilatorPoly ((Finset.univ.image v).erase (v j₀))).eval (v j₀)) •
          goodPolyEvalVec g M r (v j₀) := by
  rcases M with _ | m
  · ext ⟨_, t⟩; exact Fin.elim0 t
  · exact goodPolyEvalVec_eq_sum_block_lagrange (k := m + 1) (a := fun _ ↦ v) (fun _ ↦ hv)
      (g_val := fun _ ↦ g.eval x) (fun _ j₀ ↦ hgv j₀) (i := 0) rfl

/-- Unweighted Tamo–Barg `LinearEncodedCode F ι (k * r)` on an injective evaluation locus
`α : ι → F`. -/
noncomputable def lrcTamoBargEncoded {F ι : Type*} [Field F] [Fintype ι] {k r : ℕ}
    {g : F[X]} {α : ι → F} (hα : Function.Injective α) (hg : g.natDegree = r + 1)
    (hn : k * (r + 1) ≤ Fintype.card ι) : LinearEncodedCode F ι (k * r) where
  code := tamoBargCode α 1 g k r
  encodeLinear := (lrcMessagePolyEquiv hg k).symm.trans (tamoBargEncodingEquiv hα 1 hg hn)

@[simp]
theorem lrcTamoBargEncoded_code {F ι : Type*} [Field F] [Fintype ι] {k r : ℕ}
    {g : F[X]} {α : ι → F} (hα : Function.Injective α) (hg : g.natDegree = r + 1)
    (hn : k * (r + 1) ≤ Fintype.card ι) :
    (lrcTamoBargEncoded hα hg hn).code = tamoBargCode α 1 g k r := (rfl)

@[simp, grind =]
theorem lrcTamoBargEncoded_codeword {F ι : Type*} [Field F] [Fintype ι] {k r : ℕ}
    {g : F[X]} {α : ι → F} (hα : Function.Injective α) (hg : g.natDegree = r + 1)
    (hn : k * (r + 1) ≤ Fintype.card ι) (m : Fin (k * r) → F) (x : ι) :
    (lrcTamoBargEncoded hα hg hn).codeword m x =
      ((lrcMessagePolyEquiv hg k).symm m).1.eval (α x) := by
  simp [lrcTamoBargEncoded, LinearEncodedCode.codeword_def]

variable {F : Type*} [Field F] [DecidableEq F]

section ConstructionIII

variable {ζ k l r : ℕ} [NeZero ζ] {g : F[X]}
  {a : Fin ζ → Fin k → Fin (r + 1) → F} {c : Fin l → Fin (r + 1) → F}

private def lrcInitialEquivIII (k l r : ℕ) :
    (Fin k × Fin (r + 1)) ⊕ (Fin l × Fin (r + 1)) ≃ (Fin k ⊕ Fin l) × Fin (r + 1) :=
  (Equiv.sumProdDistrib (Fin k) (Fin l) (Fin (r + 1))).symm

private def lrcFinalEquivIII (ζ k l r : ℕ) :
    (Fin ζ × Fin k × Fin (r + 1)) ⊕ (Fin l × Fin (r + 1)) ≃
      ((Fin ζ × Fin k) ⊕ Fin l) × Fin (r + 1) :=
  (Equiv.sumCongr (Equiv.prodAssoc (Fin ζ) (Fin k) (Fin (r + 1))).symm (Equiv.refl _)).trans
    (Equiv.sumProdDistrib (Fin ζ × Fin k) (Fin l) (Fin (r + 1))).symm

omit [Field F] in
private lemma injective_lrcInitialLocusIII (ha : ∀ s i, Function.Injective (a s i))
    (hc : ∀ i, Function.Injective (c i))
    (hA : Pairwise fun p₁ p₂ : Fin ζ × Fin k ↦
      Disjoint (Finset.univ.image (a p₁.1 p₁.2)) (Finset.univ.image (a p₂.1 p₂.2)))
    (hC : Pairwise fun i₁ i₂ : Fin l ↦
      Disjoint (Finset.univ.image (c i₁)) (Finset.univ.image (c i₂)))
    (hAC : ∀ s i i', Disjoint (Finset.univ.image (a s i)) (Finset.univ.image (c i'))) :
    Function.Injective
      (Sum.elim (fun p : Fin k × Fin (r + 1) ↦ a 0 p.1 p.2)
        (fun q : Fin l × Fin (r + 1) ↦ c q.1 q.2)) :=
  injective_of_block_equiv
    (blk := Sum.elim (a 0) c) (fun t ↦ Sum.recOn t (ha 0) hc)
    (pairwiseDisjoint_sumElim_blocks (fun _ _ hne ↦ hA (fun h ↦ hne (Prod.mk.inj h).2)) hC (hAC 0))
    (lrcInitialEquivIII k l r) (by rintro (⟨i, j⟩ | ⟨i, j⟩) <;> rfl)

omit [Field F] [NeZero ζ] in
private lemma injective_lrcFinalLocus (ha : ∀ s i, Function.Injective (a s i))
    (hc : ∀ i, Function.Injective (c i))
    (hA : Pairwise fun p₁ p₂ : Fin ζ × Fin k ↦
      Disjoint (Finset.univ.image (a p₁.1 p₁.2)) (Finset.univ.image (a p₂.1 p₂.2)))
    (hC : Pairwise fun i₁ i₂ : Fin l ↦
      Disjoint (Finset.univ.image (c i₁)) (Finset.univ.image (c i₂)))
    (hAC : ∀ s i i', Disjoint (Finset.univ.image (a s i)) (Finset.univ.image (c i'))) :
    Function.Injective
      (Sum.elim (fun p : Fin ζ × Fin k × Fin (r + 1) ↦ a p.1 p.2.1 p.2.2)
        (fun q : Fin l × Fin (r + 1) ↦ c q.1 q.2)) :=
  injective_of_block_equiv
    (blk := Sum.elim (fun p : Fin ζ × Fin k ↦ a p.1 p.2) c)
    (fun t ↦ Sum.recOn t (fun p ↦ ha p.1 p.2) hc)
    (pairwiseDisjoint_sumElim_blocks hA hC (fun p i' ↦ hAC p.1 p.2 i'))
    (lrcFinalEquivIII ζ k l r) (by rintro (⟨s, i, j⟩ | ⟨i, j⟩) <;> rfl)

/-- Final `[(ζ * k + l) * (r + 1), ζ * (k * r)]` weighted Tamo–Barg `LinearEncodedCode` on
`(Fin ζ × Fin k × Fin (r + 1)) ⊕ (Fin l × Fin (r + 1))` encoded via `lrcPolyMergeEquiv`. -/
noncomputable def lrcFinalCode (hg : g.natDegree = r + 1)
    (ha : ∀ s i, Function.Injective (a s i)) (hc : ∀ i, Function.Injective (c i))
    (hA : Pairwise fun p₁ p₂ : Fin ζ × Fin k ↦
      Disjoint (Finset.univ.image (a p₁.1 p₁.2)) (Finset.univ.image (a p₂.1 p₂.2)))
    (hC : Pairwise fun i₁ i₂ : Fin l ↦
      Disjoint (Finset.univ.image (c i₁)) (Finset.univ.image (c i₂)))
    (hAC : ∀ s i i', Disjoint (Finset.univ.image (a s i)) (Finset.univ.image (c i')))
    (hga : ∀ s i j, g.eval (a s i j) = g.eval (a s i 0))
    (M : Fin ζ → Matrix (Fin r × Fin k) (Fin r × Fin k) F)
    (hM : ∀ s : Fin ζ, s ≠ 0 → IsLRCConversionMatrix g (a 0) (a s) c (M s)) :
    LinearEncodedCode F ((Fin ζ × Fin k × Fin (r + 1)) ⊕ (Fin l × Fin (r + 1))) (ζ * (k * r)) where
  code := tamoBargCode
    (Sum.elim (fun p : Fin ζ × Fin k × Fin (r + 1) ↦ a p.1 p.2.1 p.2.2)
      (fun q : Fin l × Fin (r + 1) ↦ c q.1 q.2))
    (lrcFinalMultiplier g a c) g (ζ * k) r
  encodeLinear := (mdsMergeSliceLinearEquiv (k * r) ζ).trans <|
    (LinearEquiv.piCongrRight fun _ ↦ (lrcMessagePolyEquiv hg k).symm).trans <|
      (lrcPolyMergeEquiv (c := c) hg ha hA hga hM).trans <|
        tamoBargEncodingEquiv (k := ζ * k) (injective_lrcFinalLocus ha hc hA hC hAC)
          (lrcFinalMultiplier g a c) hg (by simp [Nat.mul_assoc])

@[simp]
theorem lrcFinalCode_code (hg : g.natDegree = r + 1)
    (ha : ∀ s i, Function.Injective (a s i)) (hc : ∀ i, Function.Injective (c i))
    (hA : Pairwise fun p₁ p₂ : Fin ζ × Fin k ↦
      Disjoint (Finset.univ.image (a p₁.1 p₁.2)) (Finset.univ.image (a p₂.1 p₂.2)))
    (hC : Pairwise fun i₁ i₂ : Fin l ↦
      Disjoint (Finset.univ.image (c i₁)) (Finset.univ.image (c i₂)))
    (hAC : ∀ s i i', Disjoint (Finset.univ.image (a s i)) (Finset.univ.image (c i')))
    (hga : ∀ s i j, g.eval (a s i j) = g.eval (a s i 0))
    (M : Fin ζ → Matrix (Fin r × Fin k) (Fin r × Fin k) F)
    (hM : ∀ s : Fin ζ, s ≠ 0 → IsLRCConversionMatrix g (a 0) (a s) c (M s)) :
    (lrcFinalCode hg ha hc hA hC hAC hga M hM).code =
      tamoBargCode
        (Sum.elim (fun p : Fin ζ × Fin k × Fin (r + 1) ↦ a p.1 p.2.1 p.2.2)
          (fun q : Fin l × Fin (r + 1) ↦ c q.1 q.2))
        (lrcFinalMultiplier g a c) g (ζ * k) r := (rfl)

@[simp, grind =]
theorem lrcFinalCode_codeword (hg : g.natDegree = r + 1)
    (ha : ∀ s i, Function.Injective (a s i)) (hc : ∀ i, Function.Injective (c i))
    (hA : Pairwise fun p₁ p₂ : Fin ζ × Fin k ↦
      Disjoint (Finset.univ.image (a p₁.1 p₁.2)) (Finset.univ.image (a p₂.1 p₂.2)))
    (hC : Pairwise fun i₁ i₂ : Fin l ↦
      Disjoint (Finset.univ.image (c i₁)) (Finset.univ.image (c i₂)))
    (hAC : ∀ s i i', Disjoint (Finset.univ.image (a s i)) (Finset.univ.image (c i')))
    (hga : ∀ s i j, g.eval (a s i j) = g.eval (a s i 0))
    (M : Fin ζ → Matrix (Fin r × Fin k) (Fin r × Fin k) F)
    (hM : ∀ s : Fin ζ, s ≠ 0 → IsLRCConversionMatrix g (a 0) (a s) c (M s))
    (m : Fin (ζ * (k * r)) → F)
    (p : (Fin ζ × Fin k × Fin (r + 1)) ⊕ (Fin l × Fin (r + 1))) :
    (lrcFinalCode hg ha hc hA hC hAC hga M hM).codeword m p =
      (lrcFinalMultiplier g a c p : F) *
        (lrcPolyMergeMap hg ha hA hga M
          (fun s ↦ (lrcMessagePolyEquiv hg k).symm (mergeSlice m s))).1.eval
            (Sum.elim (fun q : Fin ζ × Fin k × Fin (r + 1) ↦ a q.1 q.2.1 q.2.2)
              (fun q : Fin l × Fin (r + 1) ↦ c q.1 q.2) p) := by
  simp [lrcFinalCode, LinearEncodedCode.codeword_def]; rfl

private noncomputable def lrcParityCoeff
    {M : Fin ζ → Matrix (Fin r × Fin k) (Fin r × Fin k) F}
    (hM : ∀ s : Fin ζ, s ≠ 0 → IsLRCConversionMatrix g (a 0) (a s) c (M s))
    (s : Fin ζ) (i : Fin l) (j₀ : Fin r) : Fin l × Fin r → F :=
  ((Submodule.mem_span_range_iff_exists_fun F).mp
    ((isLRCConversionMatrix_iff.mp (lrcEffConversionMatrix hM s)).2 i j₀)).choose

private lemma lrcParityCoeff_spec
    {M : Fin ζ → Matrix (Fin r × Fin k) (Fin r × Fin k) F}
    (hM : ∀ s : Fin ζ, s ≠ 0 → IsLRCConversionMatrix g (a 0) (a s) c (M s))
    (s : Fin ζ) (i : Fin l) (j₀ : Fin r) :
    ∑ q : Fin l × Fin r,
        lrcParityCoeff hM s i j₀ q • goodPolyEvalVec g k r (c q.1 q.2.castSucc) =
      (if s = 0 then 1 else M s) *ᵥ goodPolyEvalVec g k r (c i j₀.castSucc) :=
  ((Submodule.mem_span_range_iff_exists_fun F).mp
    ((isLRCConversionMatrix_iff.mp (lrcEffConversionMatrix hM s)).2 i j₀)).choose_spec

/-- **Construction III (`l^I = l^F = l`)**: converts `ζ` initial `[(k + l)(r + 1), k * r, r]`
Tamo–Barg codewords into a `[(ζ * k + l)(r + 1), ζ * (k * r), r]` weighted Tamo–Barg codeword by
retaining all `k * (r + 1)` information coordinates `Sum.inl (i, j)` of each initial codeword and
reading only the `l * r` punctured parity coordinates `Sum.inr (i, j₀.castSucc)` of each initial
codeword, reconstructing all `l * (r + 1)` final parity symbols via blockwise Lagrange recovery. -/
noncomputable def lrcConstructionIII (hg : g.natDegree = r + 1)
    (ha : ∀ s i, Function.Injective (a s i)) (hc : ∀ i, Function.Injective (c i))
    (hA : Pairwise fun p₁ p₂ : Fin ζ × Fin k ↦
      Disjoint (Finset.univ.image (a p₁.1 p₁.2)) (Finset.univ.image (a p₂.1 p₂.2)))
    (hC : Pairwise fun i₁ i₂ : Fin l ↦
      Disjoint (Finset.univ.image (c i₁)) (Finset.univ.image (c i₂)))
    (hAC : ∀ s i i', Disjoint (Finset.univ.image (a s i)) (Finset.univ.image (c i')))
    (hga : ∀ s i j, g.eval (a s i j) = g.eval (a s i 0))
    (hgc : ∀ i j, g.eval (c i j) = g.eval (c i 0))
    (M : Fin ζ → Matrix (Fin r × Fin k) (Fin r × Fin k) F)
    (hM : ∀ s : Fin ζ, s ≠ 0 → IsLRCConversionMatrix g (a 0) (a s) c (M s)) :
    LinearMergeConvertibleCode F
      ((Fin k × Fin (r + 1)) ⊕ (Fin l × Fin (r + 1)))
      ((Fin ζ × Fin k × Fin (r + 1)) ⊕ (Fin l × Fin (r + 1))) (k * r) ζ :=
  let eRead := lrcPuncturedParityEmb k l r
  let hαI := injective_lrcInitialLocusIII ha hc hA hC hAC
  { initialCode := lrcTamoBargEncoded hαI hg (by simp)
    finalCode := lrcFinalCode hg ha hc hA hC hAC hga M hM
    readCoords _ := Finset.univ.map eRead
    remainCoords _ := Finset.univ.map Function.Embedding.inl
    targetCoord s := ⟨fun u ↦ Sum.inl (s, unmapUnivLRC Function.Embedding.inl u),
      fun _ _ h ↦ injective_unmapUnivLRC _ (Prod.mk.inj (Sum.inl.inj h)).2⟩
    pairwiseDisjoint_target _ _ hne := Set.disjoint_left.mpr <| by
      rintro _ ⟨u₁, rfl⟩ ⟨u₂, heq⟩; exact hne (Prod.mk.inj (Sum.inl.inj heq)).1.symm
    reconstructNew r_in p := match p with
      | Sum.inl _ => 0
      | Sum.inr (i, j) =>
          let cTilde : Fin r → F := fun t ↦ c i t.castSucc
          let recPunc (j₀ : Fin r) : F :=
            ∑ s : Fin ζ,
              (annihilatorPoly (lrcBlockUnion g a \ Finset.univ.image (lrcBlockVal g (a s)))).eval
                (lrcBlockVal g c i) *
                ∑ q : Fin l × Fin r,
                  lrcParityCoeff hM s i j₀ q *
                    r_in s ⟨eRead q, Finset.mem_map_of_mem eRead (Finset.mem_univ q)⟩
          ∑ j₀ : Fin r,
            ((annihilatorPoly ((Finset.univ.image cTilde).erase (cTilde j₀))).eval (c i j) /
              (annihilatorPoly ((Finset.univ.image cTilde).erase (cTilde j₀))).eval (cTilde j₀)) *
              recPunc j₀
    remain_eq m s u := by
      have hu : u.1 = Sum.inl (unmapUnivLRC Function.Embedding.inl u) :=
        (apply_unmapUnivLRC Function.Embedding.inl u).symm
      change (lrcFinalCode hg ha hc hA hC hAC hga M hM).codeword m
          (Sum.inl (s, unmapUnivLRC Function.Embedding.inl u)) =
        (lrcTamoBargEncoded hαI hg (by simp)).codeword (mergeSlice m s) u.1
      rw [lrcFinalCode_codeword, hu, lrcTamoBargEncoded_codeword, Sum.elim_inl, Sum.elim_inl]
      exact mul_eval_lrcPolyMergeMap_eq_eval hg ha hA hga hM _ s
        (unmapUnivLRC Function.Embedding.inl u).1 (unmapUnivLRC Function.Embedding.inl u).2
    new_eq m p hp := by
      rcases p with ⟨s, ij⟩ | ⟨i, j⟩
      · refine (hp (Set.mem_iUnion.mpr ⟨s, ⟨Function.Embedding.inl ij,
          Finset.mem_map_of_mem Function.Embedding.inl (Finset.mem_univ ij)⟩, ?_⟩)).elim
        change Sum.inl (s, unmapUnivLRC Function.Embedding.inl _) = Sum.inl (s, ij)
        rw [unmapUnivLRC_mk]
      · let f : Fin ζ → goodPolySubmodule g k r :=
          fun s ↦ (lrcMessagePolyEquiv hg k).symm (mergeSlice m s)
        let F_poly := lrcPolyMergeMap hg ha hA hga M f
        let cTilde : Fin r → F := fun t ↦ c i t.castSucc
        have hcT : Function.Injective cTilde := fun _ _ h ↦ Fin.castSucc_inj.mp (hc i h)
        have hgcT : ∀ t : Fin r, g.eval (cTilde t) = g.eval (c i j) :=
          fun t ↦ (hgc i t.castSucc).trans (hgc i j).symm
        rw [lrcFinalCode_codeword, coe_lrcFinalMultiplier_inr, one_mul, Sum.elim_inr]
        change F_poly.1.eval (c i j) = _
        rw [← goodPolyBasis_repr_dotProduct_goodPolyEvalVec hg (ζ * k) F_poly.2 (c i j),
          goodPolyEvalVec_eq_sum_single_block (ζ * k) hcT hgcT, dotProduct_sum]
        refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
        rw [dotProduct_smul, smul_eq_mul,
          goodPolyBasis_repr_dotProduct_goodPolyEvalVec hg (ζ * k) F_poly.2 (cTilde j₀)]
        congr 1
        change (lrcPolyMergeMap hg ha hA hga M f).1.eval (c i j₀.castSucc) = _
        rw [lrcPolyMergeMap_def, ← Polynomial.coe_evalRingHom, map_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_comp,
          hgc i j₀.castSucc, ← lrcBlockVal_apply, eval_lrcPolyTransform,
          ← lrcParityCoeff_spec hM s i j₀, dotProduct_sum]
        congr 1
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [dotProduct_smul, smul_eq_mul,
          goodPolyBasis_repr_dotProduct_goodPolyEvalVec hg k (f s).2]
        congr 1
        symm
        exact lrcTamoBargEncoded_codeword hαI hg (by simp) (mergeSlice m s) (eRead q) }

@[simp]
theorem writeAccessCost_lrcConstructionIII (hg : g.natDegree = r + 1)
    (ha : ∀ s i, Function.Injective (a s i)) (hc : ∀ i, Function.Injective (c i))
    (hA : Pairwise fun p₁ p₂ : Fin ζ × Fin k ↦
      Disjoint (Finset.univ.image (a p₁.1 p₁.2)) (Finset.univ.image (a p₂.1 p₂.2)))
    (hC : Pairwise fun i₁ i₂ : Fin l ↦
      Disjoint (Finset.univ.image (c i₁)) (Finset.univ.image (c i₂)))
    (hAC : ∀ s i i', Disjoint (Finset.univ.image (a s i)) (Finset.univ.image (c i')))
    (hga : ∀ s i j, g.eval (a s i j) = g.eval (a s i 0))
    (hgc : ∀ i j, g.eval (c i j) = g.eval (c i 0))
    (M : Fin ζ → Matrix (Fin r × Fin k) (Fin r × Fin k) F)
    (hM : ∀ s : Fin ζ, s ≠ 0 → IsLRCConversionMatrix g (a 0) (a s) c (M s)) :
    (lrcConstructionIII hg ha hc hA hC hAC hga hgc M hM).writeAccessCost = l * (r + 1) := by
  simp [LinearMergeConvertibleCode.writeAccessCost_def, lrcConstructionIII]

@[simp]
theorem readAccessCost_lrcConstructionIII (hg : g.natDegree = r + 1)
    (ha : ∀ s i, Function.Injective (a s i)) (hc : ∀ i, Function.Injective (c i))
    (hA : Pairwise fun p₁ p₂ : Fin ζ × Fin k ↦
      Disjoint (Finset.univ.image (a p₁.1 p₁.2)) (Finset.univ.image (a p₂.1 p₂.2)))
    (hC : Pairwise fun i₁ i₂ : Fin l ↦
      Disjoint (Finset.univ.image (c i₁)) (Finset.univ.image (c i₂)))
    (hAC : ∀ s i i', Disjoint (Finset.univ.image (a s i)) (Finset.univ.image (c i')))
    (hga : ∀ s i j, g.eval (a s i j) = g.eval (a s i 0))
    (hgc : ∀ i j, g.eval (c i j) = g.eval (c i 0))
    (M : Fin ζ → Matrix (Fin r × Fin k) (Fin r × Fin k) F)
    (hM : ∀ s : Fin ζ, s ≠ 0 → IsLRCConversionMatrix g (a 0) (a s) c (M s)) :
    (lrcConstructionIII hg ha hc hA hC hAC hga hgc M hM).readAccessCost = ζ * l * r := by
  simp [LinearMergeConvertibleCode.readAccessCost_def, lrcConstructionIII, Nat.mul_assoc]

/-- **Construction III optimal LRCC and access-cost theorem**: for `2 ≤ ζ`, `1 ≤ k`, and `1 ≤ r`
(over any field `F`, including all `l ≤ k`), `lrcConstructionIII` is a linear
`[(k + l)(r + 1), k * r, r; (ζ * k + l)(r + 1), ζ * (k * r), r]` optimal LRCC with write access cost
`l * (r + 1)` and read access cost `ζ * l * r`. -/
theorem lrcConstructionIII_isOptimalLRCC_and_costs (hζ : 2 ≤ ζ) (hk : 1 ≤ k) (hr : 1 ≤ r)
    (hg : g.natDegree = r + 1) (ha : ∀ s i, Function.Injective (a s i))
    (hc : ∀ i, Function.Injective (c i))
    (hA : Pairwise fun p₁ p₂ : Fin ζ × Fin k ↦
      Disjoint (Finset.univ.image (a p₁.1 p₁.2)) (Finset.univ.image (a p₂.1 p₂.2)))
    (hC : Pairwise fun i₁ i₂ : Fin l ↦
      Disjoint (Finset.univ.image (c i₁)) (Finset.univ.image (c i₂)))
    (hAC : ∀ s i i', Disjoint (Finset.univ.image (a s i)) (Finset.univ.image (c i')))
    (hga : ∀ s i j, g.eval (a s i j) = g.eval (a s i 0))
    (hgc : ∀ i j, g.eval (c i j) = g.eval (c i 0))
    (M : Fin ζ → Matrix (Fin r × Fin k) (Fin r × Fin k) F)
    (hM : ∀ s : Fin ζ, s ≠ 0 → IsLRCConversionMatrix g (a 0) (a s) c (M s)) :
    (lrcConstructionIII hg ha hc hA hC hAC hga hgc M hM).IsOptimalLRCC r r ∧
      (lrcConstructionIII hg ha hc hA hC hAC hga hgc M hM).writeAccessCost = l * (r + 1) ∧
      (lrcConstructionIII hg ha hc hA hC hAC hga hgc M hM).readAccessCost = ζ * l * r := by
  refine ⟨LinearMergeConvertibleCode.isOptimalLRCC_iff.mpr ⟨hζ, ?_, ?_⟩,
    writeAccessCost_lrcConstructionIII hg ha hc hA hC hAC hga hgc M hM,
    readAccessCost_lrcConstructionIII hg ha hc hA hC hAC hga hgc M hM⟩
  · exact isOptimalLinearLRC_tamoBargCode_of_block_equiv hk hr (by simp) hg
      (blk := Sum.elim (a 0) c) (fun t ↦ Sum.recOn t (ha 0) hc)
      (pairwiseDisjoint_sumElim_blocks (fun _ _ hne ↦ hA (fun h ↦ hne (Prod.mk.inj h).2))
        hC (hAC 0))
      (fun t j ↦ Sum.recOn t (fun i ↦ hga 0 i j) (fun i ↦ hgc i j))
      (lrcInitialEquivIII k l r) (by rintro (⟨i, j⟩ | ⟨i, j⟩) <;> rfl) 1
  · change IsOptimalLinearLRC (lrcFinalCode hg ha hc hA hC hAC hga M hM).code (ζ * (k * r)) r
    rw [lrcFinalCode_code, ← Nat.mul_assoc]
    exact isOptimalLinearLRC_tamoBargCode_of_block_equiv (Nat.mul_pos (by omega) hk) hr
      (by simp) hg (blk := Sum.elim (fun p : Fin ζ × Fin k ↦ a p.1 p.2) c)
      (fun t ↦ Sum.recOn t (fun p ↦ ha p.1 p.2) hc)
      (pairwiseDisjoint_sumElim_blocks hA hC (fun p i' ↦ hAC p.1 p.2 i'))
      (fun t j ↦ Sum.recOn t (fun p ↦ hga p.1 p.2 j) (fun i ↦ hgc i j))
      (lrcFinalEquivIII ζ k l r) (by rintro (⟨s, i, j⟩ | ⟨i, j⟩) <;> rfl)
      (lrcFinalMultiplier g a c)

/-- Over a finite field `F`, for `2 ≤ ζ`, `1 ≤ k`, `1 ≤ r`, and `l ≤ k`, `lrcConstructionIII` is an
`((k + l)(r + 1), k * r, r; (ζ * k + l)(r + 1), ζ * (k * r), r)` optimal LRCC with optimal access
cost. -/
theorem lrcConstructionIII_hasOptimalLRCCAccessCost [Fintype F] (hζ : 2 ≤ ζ) (hk : 1 ≤ k)
    (hr : 1 ≤ r) (hl : l ≤ k) (hg : g.natDegree = r + 1)
    (ha : ∀ s i, Function.Injective (a s i)) (hc : ∀ i, Function.Injective (c i))
    (hA : Pairwise fun p₁ p₂ : Fin ζ × Fin k ↦
      Disjoint (Finset.univ.image (a p₁.1 p₁.2)) (Finset.univ.image (a p₂.1 p₂.2)))
    (hC : Pairwise fun i₁ i₂ : Fin l ↦
      Disjoint (Finset.univ.image (c i₁)) (Finset.univ.image (c i₂)))
    (hAC : ∀ s i i', Disjoint (Finset.univ.image (a s i)) (Finset.univ.image (c i')))
    (hga : ∀ s i j, g.eval (a s i j) = g.eval (a s i 0))
    (hgc : ∀ i j, g.eval (c i j) = g.eval (c i 0))
    (M : Fin ζ → Matrix (Fin r × Fin k) (Fin r × Fin k) F)
    (hM : ∀ s : Fin ζ, s ≠ 0 → IsLRCConversionMatrix g (a 0) (a s) c (M s)) :
    (lrcConstructionIII hg ha hc hA hC hAC hga hgc M hM).toMergeConvertibleCode
      |>.HasOptimalLRCCAccessCost r r := by
  obtain ⟨hOpt, hw, hrd⟩ :=
    lrcConstructionIII_isOptimalLRCC_and_costs hζ hk hr hg ha hc hA hC hAC hga hgc M hM
  exact hOpt.hasOptimalLRCCAccessCost_of_costs_eq (by simp; ring) hl hw hrd

end ConstructionIII

section ConstructionIV

variable {ζ k lI lF r : ℕ} [NeZero ζ] {g : F[X]}
  {a : Fin ζ → Fin k → Fin (r + 1) → F} {c : Fin lF → Fin (r + 1) → F}
  {b : Fin (lI - lF) → Fin (r + 1) → F}

private def lrcInitialEquivIV (k lI lF r : ℕ) :
    ((Fin k × Fin (r + 1)) ⊕ (Fin lF × Fin (r + 1))) ⊕ (Fin (lI - lF) × Fin (r + 1)) ≃
      ((Fin k ⊕ Fin lF) ⊕ Fin (lI - lF)) × Fin (r + 1) :=
  (Equiv.sumCongr (lrcInitialEquivIII k lF r) (Equiv.refl _)).trans
    (Equiv.sumProdDistrib (Fin k ⊕ Fin lF) (Fin (lI - lF)) (Fin (r + 1))).symm

omit [Field F] in
private lemma pairwiseDisjoint_initialBlocksIV
    (hA : Pairwise fun p₁ p₂ : Fin ζ × Fin k ↦
      Disjoint (Finset.univ.image (a p₁.1 p₁.2)) (Finset.univ.image (a p₂.1 p₂.2)))
    (hC : Pairwise fun i₁ i₂ : Fin lF ↦
      Disjoint (Finset.univ.image (c i₁)) (Finset.univ.image (c i₂)))
    (hB : Pairwise fun i₁ i₂ : Fin (lI - lF) ↦
      Disjoint (Finset.univ.image (b i₁)) (Finset.univ.image (b i₂)))
    (hAC : ∀ s i i', Disjoint (Finset.univ.image (a s i)) (Finset.univ.image (c i')))
    (hBA₀ : ∀ i i', Disjoint (Finset.univ.image (b i)) (Finset.univ.image (a 0 i')))
    (hBC : ∀ i i', Disjoint (Finset.univ.image (b i)) (Finset.univ.image (c i'))) :
    Pairwise fun t₁ t₂ : (Fin k ⊕ Fin lF) ⊕ Fin (lI - lF) ↦
      Disjoint (Finset.univ.image (Sum.elim (Sum.elim (a 0) c) b t₁))
        (Finset.univ.image (Sum.elim (Sum.elim (a 0) c) b t₂)) :=
  pairwiseDisjoint_sumElim_blocks
    (pairwiseDisjoint_sumElim_blocks (fun _ _ hne ↦ hA (fun h ↦ hne (Prod.mk.inj h).2))
      hC (hAC 0))
    hB (fun t u ↦ Sum.recOn t (fun i ↦ (hBA₀ u i).symm) (fun i ↦ (hBC u i).symm))

omit [Field F] in
private lemma injective_lrcInitialLocusIV (ha : ∀ s i, Function.Injective (a s i))
    (hc : ∀ i, Function.Injective (c i)) (hb : ∀ i, Function.Injective (b i))
    (hA : Pairwise fun p₁ p₂ : Fin ζ × Fin k ↦
      Disjoint (Finset.univ.image (a p₁.1 p₁.2)) (Finset.univ.image (a p₂.1 p₂.2)))
    (hC : Pairwise fun i₁ i₂ : Fin lF ↦
      Disjoint (Finset.univ.image (c i₁)) (Finset.univ.image (c i₂)))
    (hB : Pairwise fun i₁ i₂ : Fin (lI - lF) ↦
      Disjoint (Finset.univ.image (b i₁)) (Finset.univ.image (b i₂)))
    (hAC : ∀ s i i', Disjoint (Finset.univ.image (a s i)) (Finset.univ.image (c i')))
    (hBA₀ : ∀ i i', Disjoint (Finset.univ.image (b i)) (Finset.univ.image (a 0 i')))
    (hBC : ∀ i i', Disjoint (Finset.univ.image (b i)) (Finset.univ.image (c i'))) :
    Function.Injective
      (Sum.elim
        (Sum.elim (fun p : Fin k × Fin (r + 1) ↦ a 0 p.1 p.2)
          (fun q : Fin lF × Fin (r + 1) ↦ c q.1 q.2))
        (fun u : Fin (lI - lF) × Fin (r + 1) ↦ b u.1 u.2)) :=
  injective_of_block_equiv
    (blk := Sum.elim (Sum.elim (a 0) c) b)
    (fun t ↦ Sum.recOn t (fun t' ↦ Sum.recOn t' (ha 0) hc) hb)
    (pairwiseDisjoint_initialBlocksIV hA hC hB hAC hBA₀ hBC)
    (lrcInitialEquivIV k lI lF r)
    (by rintro ((⟨i, j⟩ | ⟨i, j⟩) | ⟨i, j⟩) <;> rfl)

/-- **Construction IV (`l^F ≤ l^I`)**: extends `lrcConstructionIII` with `(lI - lF) * (r + 1)`
unaccessed parity coordinates indexed by `b`, achieving write access cost `lF * (r + 1)` and read
access cost `ζ * lF * r`. -/
noncomputable def lrcConstructionIV (hg : g.natDegree = r + 1)
    (ha : ∀ s i, Function.Injective (a s i)) (hc : ∀ i, Function.Injective (c i))
    (hb : ∀ i, Function.Injective (b i))
    (hA : Pairwise fun p₁ p₂ : Fin ζ × Fin k ↦
      Disjoint (Finset.univ.image (a p₁.1 p₁.2)) (Finset.univ.image (a p₂.1 p₂.2)))
    (hC : Pairwise fun i₁ i₂ : Fin lF ↦
      Disjoint (Finset.univ.image (c i₁)) (Finset.univ.image (c i₂)))
    (hB : Pairwise fun i₁ i₂ : Fin (lI - lF) ↦
      Disjoint (Finset.univ.image (b i₁)) (Finset.univ.image (b i₂)))
    (hAC : ∀ s i i', Disjoint (Finset.univ.image (a s i)) (Finset.univ.image (c i')))
    (hBA₀ : ∀ i i', Disjoint (Finset.univ.image (b i)) (Finset.univ.image (a 0 i')))
    (hBC : ∀ i i', Disjoint (Finset.univ.image (b i)) (Finset.univ.image (c i')))
    (hga : ∀ s i j, g.eval (a s i j) = g.eval (a s i 0))
    (hgc : ∀ i j, g.eval (c i j) = g.eval (c i 0))
    (M : Fin ζ → Matrix (Fin r × Fin k) (Fin r × Fin k) F)
    (hM : ∀ s : Fin ζ, s ≠ 0 → IsLRCConversionMatrix g (a 0) (a s) c (M s)) :
    LinearMergeConvertibleCode F
      (((Fin k × Fin (r + 1)) ⊕ (Fin lF × Fin (r + 1))) ⊕ (Fin (lI - lF) × Fin (r + 1)))
      ((Fin ζ × Fin k × Fin (r + 1)) ⊕ (Fin lF × Fin (r + 1))) (k * r) ζ :=
  let eRem : Fin k × Fin (r + 1) ↪
      ((Fin k × Fin (r + 1)) ⊕ (Fin lF × Fin (r + 1))) ⊕ (Fin (lI - lF) × Fin (r + 1)) :=
    Function.Embedding.inl.trans Function.Embedding.inl
  let eRead : Fin lF × Fin r ↪
      ((Fin k × Fin (r + 1)) ⊕ (Fin lF × Fin (r + 1))) ⊕ (Fin (lI - lF) × Fin (r + 1)) :=
    (lrcPuncturedParityEmb k lF r).trans Function.Embedding.inl
  let hαI_IV := injective_lrcInitialLocusIV ha hc hb hA hC hB hAC hBA₀ hBC
  let CIII := lrcConstructionIII hg ha hc hA hC hAC hga hgc M hM
  { initialCode := lrcTamoBargEncoded hαI_IV hg (by simp; nlinarith)
    finalCode := lrcFinalCode hg ha hc hA hC hAC hga M hM
    readCoords _ := Finset.univ.map eRead
    remainCoords _ := Finset.univ.map eRem
    targetCoord s := ⟨fun u ↦ Sum.inl (s, unmapUnivLRC eRem u),
      fun _ _ h ↦ injective_unmapUnivLRC eRem (Prod.mk.inj (Sum.inl.inj h)).2⟩
    pairwiseDisjoint_target _ _ hne := Set.disjoint_left.mpr <| by
      rintro _ ⟨u₁, rfl⟩ ⟨u₂, heq⟩; exact hne (Prod.mk.inj (Sum.inl.inj heq)).1.symm
    reconstructNew r_in p :=
      CIII.reconstructNew
        (fun s x ↦ r_in s ⟨eRead (unmapUnivLRC (lrcPuncturedParityEmb k lF r) x),
          Finset.mem_map_of_mem eRead (Finset.mem_univ _)⟩) p
    remain_eq m s u := by
      have hu : u.1 = Sum.inl (Sum.inl (unmapUnivLRC eRem u)) := (apply_unmapUnivLRC eRem u).symm
      change (lrcFinalCode hg ha hc hA hC hAC hga M hM).codeword m
          (Sum.inl (s, unmapUnivLRC eRem u)) =
        (lrcTamoBargEncoded hαI_IV hg (by simp; nlinarith)).codeword (mergeSlice m s) u.1
      rw [lrcFinalCode_codeword, hu, lrcTamoBargEncoded_codeword, Sum.elim_inl, Sum.elim_inl,
        Sum.elim_inl]
      exact mul_eval_lrcPolyMergeMap_eq_eval hg ha hA hga hM _ s
        (unmapUnivLRC eRem u).1 (unmapUnivLRC eRem u).2
    new_eq m p hp := by
      have hpIII : p ∉ ⋃ s, Set.range (CIII.targetCoord s) := by
        intro hmem; obtain ⟨s, u, rfl⟩ := Set.mem_iUnion.mp hmem
        let ij := unmapUnivLRC Function.Embedding.inl u
        refine hp (Set.mem_iUnion.mpr
          ⟨s, ⟨eRem ij, Finset.mem_map_of_mem eRem (Finset.mem_univ ij)⟩, ?_⟩)
        change Sum.inl (s, unmapUnivLRC eRem _) = Sum.inl (s, ij); rw [unmapUnivLRC_mk]
      refine (CIII.new_eq m p hpIII).trans ?_
      refine congrArg (fun f ↦ CIII.reconstructNew f p) ?_
      ext s x
      have hx : x.1 = lrcPuncturedParityEmb k lF r
          (unmapUnivLRC (lrcPuncturedParityEmb k lF r) x) :=
        (apply_unmapUnivLRC (lrcPuncturedParityEmb k lF r) x).symm
      change (lrcTamoBargEncoded (injective_lrcInitialLocusIII ha hc hA hC hAC) hg
          (by simp)).codeword (mergeSlice m s) x.1 =
        (lrcTamoBargEncoded hαI_IV hg (by simp; nlinarith)).codeword (mergeSlice m s) (eRead _)
      rw [hx, lrcTamoBargEncoded_codeword, lrcTamoBargEncoded_codeword]; rfl }

@[simp]
theorem writeAccessCost_lrcConstructionIV (hg : g.natDegree = r + 1)
    (ha : ∀ s i, Function.Injective (a s i)) (hc : ∀ i, Function.Injective (c i))
    (hb : ∀ i, Function.Injective (b i))
    (hA : Pairwise fun p₁ p₂ : Fin ζ × Fin k ↦
      Disjoint (Finset.univ.image (a p₁.1 p₁.2)) (Finset.univ.image (a p₂.1 p₂.2)))
    (hC : Pairwise fun i₁ i₂ : Fin lF ↦
      Disjoint (Finset.univ.image (c i₁)) (Finset.univ.image (c i₂)))
    (hB : Pairwise fun i₁ i₂ : Fin (lI - lF) ↦
      Disjoint (Finset.univ.image (b i₁)) (Finset.univ.image (b i₂)))
    (hAC : ∀ s i i', Disjoint (Finset.univ.image (a s i)) (Finset.univ.image (c i')))
    (hBA₀ : ∀ i i', Disjoint (Finset.univ.image (b i)) (Finset.univ.image (a 0 i')))
    (hBC : ∀ i i', Disjoint (Finset.univ.image (b i)) (Finset.univ.image (c i')))
    (hga : ∀ s i j, g.eval (a s i j) = g.eval (a s i 0))
    (hgc : ∀ i j, g.eval (c i j) = g.eval (c i 0))
    (M : Fin ζ → Matrix (Fin r × Fin k) (Fin r × Fin k) F)
    (hM : ∀ s : Fin ζ, s ≠ 0 → IsLRCConversionMatrix g (a 0) (a s) c (M s)) :
    (lrcConstructionIV hg ha hc hb hA hC hB hAC hBA₀ hBC hga hgc M hM).writeAccessCost =
      lF * (r + 1) := by
  simp [LinearMergeConvertibleCode.writeAccessCost_def, lrcConstructionIV]

@[simp]
theorem readAccessCost_lrcConstructionIV (hg : g.natDegree = r + 1)
    (ha : ∀ s i, Function.Injective (a s i)) (hc : ∀ i, Function.Injective (c i))
    (hb : ∀ i, Function.Injective (b i))
    (hA : Pairwise fun p₁ p₂ : Fin ζ × Fin k ↦
      Disjoint (Finset.univ.image (a p₁.1 p₁.2)) (Finset.univ.image (a p₂.1 p₂.2)))
    (hC : Pairwise fun i₁ i₂ : Fin lF ↦
      Disjoint (Finset.univ.image (c i₁)) (Finset.univ.image (c i₂)))
    (hB : Pairwise fun i₁ i₂ : Fin (lI - lF) ↦
      Disjoint (Finset.univ.image (b i₁)) (Finset.univ.image (b i₂)))
    (hAC : ∀ s i i', Disjoint (Finset.univ.image (a s i)) (Finset.univ.image (c i')))
    (hBA₀ : ∀ i i', Disjoint (Finset.univ.image (b i)) (Finset.univ.image (a 0 i')))
    (hBC : ∀ i i', Disjoint (Finset.univ.image (b i)) (Finset.univ.image (c i')))
    (hga : ∀ s i j, g.eval (a s i j) = g.eval (a s i 0))
    (hgc : ∀ i j, g.eval (c i j) = g.eval (c i 0))
    (M : Fin ζ → Matrix (Fin r × Fin k) (Fin r × Fin k) F)
    (hM : ∀ s : Fin ζ, s ≠ 0 → IsLRCConversionMatrix g (a 0) (a s) c (M s)) :
    (lrcConstructionIV hg ha hc hb hA hC hB hAC hBA₀ hBC hga hgc M hM).readAccessCost =
      ζ * lF * r := by
  simp [LinearMergeConvertibleCode.readAccessCost_def, lrcConstructionIV, Nat.mul_assoc]

/-- **Construction IV optimal LRCC and access-cost theorem**: for `2 ≤ ζ`, `1 ≤ k`, `1 ≤ r`, and
`lF ≤ lI` (over any field `F`, including all `lF ≤ min k lI`), `lrcConstructionIV` is a linear
`[(k + lI)(r + 1), k * r, r; (ζ * k + lF)(r + 1), ζ * (k * r), r]` optimal LRCC with write access
cost `lF * (r + 1)` and read access cost `ζ * lF * r`. -/
theorem lrcConstructionIV_isOptimalLRCC_and_costs (hζ : 2 ≤ ζ) (hk : 1 ≤ k) (hr : 1 ≤ r)
    (hlF : lF ≤ lI) (hg : g.natDegree = r + 1)
    (ha : ∀ s i, Function.Injective (a s i)) (hc : ∀ i, Function.Injective (c i))
    (hb : ∀ i, Function.Injective (b i))
    (hA : Pairwise fun p₁ p₂ : Fin ζ × Fin k ↦
      Disjoint (Finset.univ.image (a p₁.1 p₁.2)) (Finset.univ.image (a p₂.1 p₂.2)))
    (hC : Pairwise fun i₁ i₂ : Fin lF ↦
      Disjoint (Finset.univ.image (c i₁)) (Finset.univ.image (c i₂)))
    (hB : Pairwise fun i₁ i₂ : Fin (lI - lF) ↦
      Disjoint (Finset.univ.image (b i₁)) (Finset.univ.image (b i₂)))
    (hAC : ∀ s i i', Disjoint (Finset.univ.image (a s i)) (Finset.univ.image (c i')))
    (hBA₀ : ∀ i i', Disjoint (Finset.univ.image (b i)) (Finset.univ.image (a 0 i')))
    (hBC : ∀ i i', Disjoint (Finset.univ.image (b i)) (Finset.univ.image (c i')))
    (hga : ∀ s i j, g.eval (a s i j) = g.eval (a s i 0))
    (hgc : ∀ i j, g.eval (c i j) = g.eval (c i 0))
    (hgb : ∀ i j, g.eval (b i j) = g.eval (b i 0))
    (M : Fin ζ → Matrix (Fin r × Fin k) (Fin r × Fin k) F)
    (hM : ∀ s : Fin ζ, s ≠ 0 → IsLRCConversionMatrix g (a 0) (a s) c (M s)) :
    Fintype.card (((Fin k × Fin (r + 1)) ⊕ (Fin lF × Fin (r + 1))) ⊕
        (Fin (lI - lF) × Fin (r + 1))) = (k + lI) * (r + 1) ∧
      Fintype.card ((Fin ζ × Fin k × Fin (r + 1)) ⊕ (Fin lF × Fin (r + 1))) =
        (ζ * k + lF) * (r + 1) ∧
      (lrcConstructionIV hg ha hc hb hA hC hB hAC hBA₀ hBC hga hgc M hM).IsOptimalLRCC r r ∧
      (lrcConstructionIV hg ha hc hb hA hC hB hAC hBA₀ hBC hga hgc M hM).writeAccessCost =
        lF * (r + 1) ∧
      (lrcConstructionIV hg ha hc hb hA hC hB hAC hBA₀ hBC hga hgc M hM).readAccessCost =
        ζ * lF * r := by
  have hcardI : Fintype.card (((Fin k × Fin (r + 1)) ⊕ (Fin lF × Fin (r + 1))) ⊕
      (Fin (lI - lF) × Fin (r + 1))) = (k + lI) * (r + 1) := by
    have hl_eq : lF + (lI - lF) = lI := Nat.add_sub_of_le hlF
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    calc k * (r + 1) + lF * (r + 1) + (lI - lF) * (r + 1)
        = (k + (lF + (lI - lF))) * (r + 1) := by ring
      _ = (k + lI) * (r + 1) := by rw [hl_eq]
  have ⟨hOptIII, _, _⟩ :=
    lrcConstructionIII_isOptimalLRCC_and_costs hζ hk hr hg ha hc hA hC hAC hga hgc M hM
  obtain ⟨-, -, hOptF⟩ := LinearMergeConvertibleCode.isOptimalLRCC_iff.mp hOptIII
  refine ⟨hcardI, by simp; ring,
    LinearMergeConvertibleCode.isOptimalLRCC_iff.mpr ⟨hζ, ?_, hOptF⟩,
    writeAccessCost_lrcConstructionIV hg ha hc hb hA hC hB hAC hBA₀ hBC hga hgc M hM,
    readAccessCost_lrcConstructionIV hg ha hc hb hA hC hB hAC hBA₀ hBC hga hgc M hM⟩
  exact isOptimalLinearLRC_tamoBargCode_of_block_equiv hk hr (by simp; omega) hg
    (blk := Sum.elim (Sum.elim (a 0) c) b)
    (fun t ↦ Sum.recOn t (fun t' ↦ Sum.recOn t' (ha 0) hc) hb)
    (pairwiseDisjoint_initialBlocksIV hA hC hB hAC hBA₀ hBC)
    (fun t j ↦ Sum.recOn t (fun t' ↦ Sum.recOn t' (fun i ↦ hga 0 i j) (fun i ↦ hgc i j))
      (fun i ↦ hgb i j))
    (lrcInitialEquivIV k lI lF r)
    (by rintro ((⟨i, j⟩ | ⟨i, j⟩) | ⟨i, j⟩) <;> rfl) 1

/-- Over a finite field `F`, for `2 ≤ ζ`, `1 ≤ k`, `1 ≤ r`, and `lF ≤ min k lI`,
`lrcConstructionIV` has initial block length `(k + lI)(r + 1)` and is an
`((k + lI)(r + 1), k * r, r; (ζ * k + lF)(r + 1), ζ * (k * r), r)` optimal LRCC with optimal
access cost. -/
theorem lrcConstructionIV_hasOptimalLRCCAccessCost [Fintype F] (hζ : 2 ≤ ζ) (hk : 1 ≤ k)
    (hr : 1 ≤ r) (hlF : lF ≤ min k lI) (hg : g.natDegree = r + 1)
    (ha : ∀ s i, Function.Injective (a s i)) (hc : ∀ i, Function.Injective (c i))
    (hb : ∀ i, Function.Injective (b i))
    (hA : Pairwise fun p₁ p₂ : Fin ζ × Fin k ↦
      Disjoint (Finset.univ.image (a p₁.1 p₁.2)) (Finset.univ.image (a p₂.1 p₂.2)))
    (hC : Pairwise fun i₁ i₂ : Fin lF ↦
      Disjoint (Finset.univ.image (c i₁)) (Finset.univ.image (c i₂)))
    (hB : Pairwise fun i₁ i₂ : Fin (lI - lF) ↦
      Disjoint (Finset.univ.image (b i₁)) (Finset.univ.image (b i₂)))
    (hAC : ∀ s i i', Disjoint (Finset.univ.image (a s i)) (Finset.univ.image (c i')))
    (hBA₀ : ∀ i i', Disjoint (Finset.univ.image (b i)) (Finset.univ.image (a 0 i')))
    (hBC : ∀ i i', Disjoint (Finset.univ.image (b i)) (Finset.univ.image (c i')))
    (hga : ∀ s i j, g.eval (a s i j) = g.eval (a s i 0))
    (hgc : ∀ i j, g.eval (c i j) = g.eval (c i 0))
    (hgb : ∀ i j, g.eval (b i j) = g.eval (b i 0))
    (M : Fin ζ → Matrix (Fin r × Fin k) (Fin r × Fin k) F)
    (hM : ∀ s : Fin ζ, s ≠ 0 → IsLRCConversionMatrix g (a 0) (a s) c (M s)) :
    Fintype.card (((Fin k × Fin (r + 1)) ⊕ (Fin lF × Fin (r + 1))) ⊕
        (Fin (lI - lF) × Fin (r + 1))) = (k + lI) * (r + 1) ∧
      ((lrcConstructionIV hg ha hc hb hA hC hB hAC hBA₀ hBC hga hgc M hM).toMergeConvertibleCode
        |>.HasOptimalLRCCAccessCost r r) := by
  have ⟨hlF_k, hlF_lI⟩ := le_min_iff.mp hlF
  obtain ⟨hcardI, hcardF, hOpt, hw, hrd⟩ :=
    lrcConstructionIV_isOptimalLRCC_and_costs hζ hk hr hlF_lI hg ha hc hb hA hC hB hAC hBA₀ hBC
      hga hgc hgb M hM
  exact ⟨hcardI, hOpt.hasOptimalLRCCAccessCost_of_costs_eq hcardF hlF_k hw hrd⟩

end ConstructionIV

end ConstructionsIIIAndIV

/-! ### Erratum 1 counterexamples to the literal Section III `n^F` formula -/

section ErratumSection3

/-- **Erratum 1 general counterexample (`n^F = (k + l^F)(r + 1)`)**: over any nontrivial finite
alphabet `F`, whenever `1 ≤ r` and `lF < (ζ - 1) * k` (in particular whenever `2 ≤ ζ`, `1 ≤ k`, and
`lF < k`), no `(n^F, ζ * (k * r), r)`-LRC exists at the literal prose length
`n^F = (k + lF) * (r + 1)`. -/
theorem erratum_section_3_no_lrc_of_literal_nF {F : Type*} [Fintype F] [Nontrivial F]
    {ζ k lF r : ℕ} (hr : 1 ≤ r) (hlt : lF < (ζ - 1) * k) :
    ¬ ∃ C : Set (Fin ((k + lF) * (r + 1)) → F), IsLRC C (ζ * (k * r)) r := by
  rintro ⟨C, hC⟩
  rw [isLRC_def] at hC
  obtain ⟨-, -, -, hcard, hloc⟩ := hC
  have hrate := hloc.mul_succ_le_card_mul hcard
  rw [Fintype.card_fin] at hrate
  have hζ : 1 ≤ ζ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hlt
  have hsum : (ζ - 1) * k + k = ζ * k := by
    simpa [Nat.sub_mul, one_mul] using Nat.sub_add_cancel (Nat.le_mul_of_pos_left k hζ)
  have hk_lt : k + lF < ζ * k := by omega
  have hr_pos : 0 < r * (r + 1) := by positivity
  have hmul_lt : (k + lF) * (r * (r + 1)) < (ζ * k) * (r * (r + 1)) :=
    Nat.mul_lt_mul_of_pos_right hk_lt hr_pos
  nlinarith

local instance instFactPrimeNineteenLRCMerge : Fact (Nat.Prime 19) := ⟨by decide⟩

private def zmod19Blocks : Fin 2 → Fin 2 → Fin 3 → ZMod 19 :=
  ![![![1, 7, 11], ![8, 18, 12]], ![![2, 14, 3], ![16, 17, 5]]]

private def zmod19Parity : Fin 1 → Fin 3 → ZMod 19 := ![![4, 9, 6]]

private def zmod19ConvMat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (ZMod 19) :=
  Matrix.reindex ((Equiv.prodComm (Fin 2) (Fin 2)).trans finProdFinEquiv).symm
    ((Equiv.prodComm (Fin 2) (Fin 2)).trans finProdFinEquiv).symm
    ![![10, 0, 16, 0], ![0, 5, 0, 8], ![14, 0, 6, 0], ![0, 7, 0, 3]]

private lemma isLRCConversionMatrix_zmod19ConvMat :
    IsLRCConversionMatrix (X ^ 3 : (ZMod 19)[X]) (zmod19Blocks 0) (zmod19Blocks 1) zmod19Parity
      zmod19ConvMat := by
  have hbv : ∀ {m : ℕ} (v : Fin m → Fin 3 → ZMod 19),
      lrcBlockVal (X ^ 3 : (ZMod 19)[X]) v = fun t ↦ (v t 0) ^ 3 := fun v ↦ by ext t; simp
  have hθ : lrcNodalRatio (X ^ 3 : (ZMod 19)[X]) (zmod19Blocks 0) (zmod19Blocks 1) zmod19Parity =
      ![5, 15] := by
    ext i; rw [lrcNodalRatio_eq_mdsNodalRatio, mdsNodalRatio_eq_prod_div_prod, hbv, hbv, hbv]
    fin_cases i <;> simp only [zmod19Blocks, zmod19Parity] <;>
      rw [div_eq_iff (by decide)] <;> decide
  refine isLRCConversionMatrix_iff.mpr ⟨fun i j ↦ ?_, fun i j₀ ↦ ?_⟩
  · rw [congrFun hθ i]
    ext p
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, goodPolyEvalVec_apply,
      Polynomial.eval_pow, Polynomial.eval_X, Pi.smul_apply, smul_eq_mul, zmod19ConvMat,
      zmod19Blocks]
    revert i j p; decide
  · rw [Submodule.mem_span_range_iff_exists_fun]
    fin_cases i; fin_cases j₀
    · refine ⟨fun q ↦ if q.2 = 0 then 15 else 12, ?_⟩
      ext p
      simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, goodPolyEvalVec_apply,
        Polynomial.eval_pow, Polynomial.eval_X, zmod19ConvMat, zmod19Parity]
      revert p; decide
    · refine ⟨fun q ↦ if q.2 = 0 then 11 else 16, ?_⟩
      ext p
      simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, goodPolyEvalVec_apply,
        Polynomial.eval_pow, Polynomial.eval_X, zmod19ConvMat, zmod19Parity]
      revert p; decide

/-- **Erratum 1 concrete `ZMod 19` counterexample and intended-domain non-vacuity**: at
`q = 19, ζ = 2, r = 2, k = 2, lI = 1, lF = 1`, all parameter and field-size hypotheses of
Section III hold and `lrcConstructionIII` produces a genuine `[9, 4, 2; 15, 8, 2]` optimal LRCC
with optimal access cost (`write = 3`, `read = 4`), whereas no
`MergeConvertibleCode (ZMod 19) (Fin ((2 + 1) * (2 + 1))) (Fin ((2 + 1) * (2 + 1))) (2 * 2) 2`
satisfies `IsLRCC 2 2` at the literal prose length `n^F = (2 + 1) * (2 + 1) = 9`. -/
theorem erratum_section_3_zmod_19_counterexample :
    (2 ≤ 2 ∧ 1 ≤ 2 ∧ 1 ≤ 2 ∧ 1 ≤ min 2 1 ∧
      2 * (2 + 1) ∣ Fintype.card (ZMod 19) - 1 ∧
      2 * (2 + 1) * max (2 + 1) (⌈(1 : ℚ) / 2⌉₊ + 2) + 1 ≤ Fintype.card (ZMod 19)) ∧
    (∃ L : LinearMergeConvertibleCode (ZMod 19) (Fin ((2 + 1) * (2 + 1)))
        (Fin ((2 * 2 + 1) * (2 + 1))) (2 * 2) 2,
      L.toMergeConvertibleCode.HasOptimalLRCCAccessCost 2 2 ∧
        L.writeAccessCost = 1 * (2 + 1) ∧ L.readAccessCost = 2 * 1 * 2) ∧
    ¬ ∃ M : MergeConvertibleCode (ZMod 19) (Fin ((2 + 1) * (2 + 1)))
        (Fin ((2 + 1) * (2 + 1))) (2 * 2) 2, M.IsLRCC 2 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have hceil : ⌈(1 : ℚ) / 2⌉₊ = 1 :=
      (Nat.ceil_eq_iff (by omega)).mpr ⟨by norm_num, by norm_num⟩
    rw [hceil, ZMod.card 19]; decide
  · have hg : (X ^ 3 : (ZMod 19)[X]).natDegree = 2 + 1 := Polynomial.natDegree_X_pow 3
    have ha : ∀ s i, Function.Injective (zmod19Blocks s i) := by
      intro s i; fin_cases s <;> fin_cases i <;> decide
    have hc : ∀ i, Function.Injective (zmod19Parity i) := by intro i; fin_cases i; decide
    have hA : Pairwise fun p₁ p₂ : Fin 2 × Fin 2 ↦
        Disjoint (Finset.univ.image (zmod19Blocks p₁.1 p₁.2))
          (Finset.univ.image (zmod19Blocks p₂.1 p₂.2)) := by
      rintro ⟨s₁, i₁⟩ ⟨s₂, i₂⟩ hne
      fin_cases s₁ <;> fin_cases i₁ <;> fin_cases s₂ <;> fin_cases i₂ <;>
        first | exact absurd rfl hne | decide
    have hC : Pairwise fun i₁ i₂ : Fin 1 ↦
        Disjoint (Finset.univ.image (zmod19Parity i₁)) (Finset.univ.image (zmod19Parity i₂)) := by
      intro i₁ i₂ hne; fin_cases i₁; fin_cases i₂; exact absurd rfl hne
    have hAC : ∀ s i i',
        Disjoint (Finset.univ.image (zmod19Blocks s i)) (Finset.univ.image (zmod19Parity i')) := by
      intro s i i'; fin_cases s <;> fin_cases i <;> fin_cases i' <;> decide
    have hga : ∀ s i j,
        (X ^ 3 : (ZMod 19)[X]).eval (zmod19Blocks s i j) =
          (X ^ 3 : (ZMod 19)[X]).eval (zmod19Blocks s i 0) := by
      simp only [Polynomial.eval_pow, Polynomial.eval_X]
      intro s i j; fin_cases s <;> fin_cases i <;> fin_cases j <;> decide
    have hgc : ∀ i j,
        (X ^ 3 : (ZMod 19)[X]).eval (zmod19Parity i j) =
          (X ^ 3 : (ZMod 19)[X]).eval (zmod19Parity i 0) := by
      simp only [Polynomial.eval_pow, Polynomial.eval_X]
      intro i j; fin_cases i; fin_cases j <;> decide
    have hM : ∀ s : Fin 2, s ≠ 0 →
        IsLRCConversionMatrix (X ^ 3 : (ZMod 19)[X]) (zmod19Blocks 0) (zmod19Blocks s)
          zmod19Parity ((fun _ : Fin 2 ↦ zmod19ConvMat) s) := by
      intro s hs; fin_cases s
      · exact (hs rfl).elim
      · exact isLRCConversionMatrix_zmod19ConvMat
    let L₀ := lrcConstructionIII hg ha hc hA hC hAC hga hgc (fun _ ↦ zmod19ConvMat) hM
    have hopt₀ := lrcConstructionIII_hasOptimalLRCCAccessCost (by omega) (by omega) (by omega)
      (by omega) hg ha hc hA hC hAC hga hgc (fun _ ↦ zmod19ConvMat) hM
    let eI : Fin ((2 + 1) * (2 + 1)) ≃ (Fin 2 × Fin 3) ⊕ (Fin 1 × Fin 3) :=
      Fintype.equivOfCardEq (by decide)
    let eF : Fin ((2 * 2 + 1) * (2 + 1)) ≃ (Fin 2 × Fin 2 × Fin 3) ⊕ (Fin 1 × Fin 3) :=
      Fintype.equivOfCardEq (by decide)
    refine ⟨L₀.reindex eI eF, ?_, by simp [L₀], by simp [L₀]⟩
    simpa using hopt₀
  · rintro ⟨M, hM⟩
    exact erratum_section_3_no_lrc_of_literal_nF (F := ZMod 19) (ζ := 2) (k := 2) (lF := 1)
      (r := 2) (by omega) (by omega)
      ⟨M.finalCode.carrier, (MergeConvertibleCode.isLRCC_iff.mp hM).2.2⟩

end ErratumSection3

end Papers.arxiv_2308_06802
