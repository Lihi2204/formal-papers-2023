module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Cohen-Addad, Chenglin Fan, Suprovat
   Ghoshal, Euiwoong Lee, Arnaud de Mesmay, Alantha Newman, Tony Chang Wang, "A PTAS for
   $\ell_0$-Low Rank Approximation: Solving Dense CSPs over Reals", arXiv:2311.00892,
   https://arxiv.org/abs/2311.00892. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00892.Defs
public import Papers.arxiv_2311_00892.LayersAndBlocks
public import Papers.arxiv_2311_00892.VotingCore
public import Papers.arxiv_2311_00892.VotingLemma
public import Papers.arxiv_2311_00892.PTASParams
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase 2 Row and Column Voting Transformations (`main.tex` §4.2)

Formalizes Phase 2's projected-prefix voting transformations via Lemma `lem:min`
(`main.tex:1046–1125`), preserving subspace membership, controlling mistaken-row fractions so
that perturbed layers remain a valid `LayerSystem`, and bounding the `ℓ₀` approximation blow-up.

## Main definitions

* `restrictProjectedSample`: restricts a `VotingSample` to a prefix of layers and projects onto a
  subspace.

## Main results

* `isTauGoodLayer_starProjection`: orthogonal projection preserves `IsTauGoodLayer`.
* `inner_eq_inner_proj_left`: inner-product reduction to `projectedSubspace`.
* `exists_phase2_row_voted`: one-sided Phase 2 voting transformation.
-/

public section

namespace Papers.arxiv_2311_00892

open Finset Matrix
open scoped BigOperators InnerProductSpace RealInnerProductSpace

/-! ### Phase 2 voting transformations (`main.tex:1046–1125`) -/

/-- Orthogonal projection preserves `IsTauGoodLayer`, since the preimage of an affine subspace
under a linear map is an affine subspace. -/
theorem isTauGoodLayer_starProjection {n k t : ℕ}
    {v : Fin n → EuclideanSpace ℝ (Fin k)} {N : Finset (Fin n)} {τ : ℝ}
    {s : Fin t → Fin n} (TI : Submodule ℝ (EuclideanSpace ℝ (Fin k)))
    (hgood : IsTauGoodLayer v N τ s) :
    IsTauGoodLayer (fun q => TI.starProjection (v q)) N τ s := by
  rw [isTauGoodLayer_iff] at hgood ⊢
  intro B
  let f : EuclideanSpace ℝ (Fin k) →ᵃ[ℝ] EuclideanSpace ℝ (Fin k) :=
    TI.starProjection.toLinearMap.toAffineMap
  exact hgood (B.comap f)

/-- Restricting a `VotingSample L t` to a prefix `m ≤ ℓ` and projecting onto `TI`. -/
def restrictProjectedSample {n k ℓ t : ℕ} {v : Fin n → EuclideanSpace ℝ (Fin k)}
    {δ₀ : ℝ} (L : LayerSystem v δ₀ ℓ) (m : ℕ) (hm : m ≤ ℓ)
    (TI : Submodule ℝ (EuclideanSpace ℝ (Fin k))) (ω : VotingSample L t) :
    VotingSample ((L.take m hm).projectOnto TI) t :=
  fun r p => ω ⟨r.val, lt_of_lt_of_le r.isLt hm⟩ p

/-- Splitting a `VotingSample L t` into its projected prefix on `Fin m` and its suffix. -/
private def votingSamplePrefixEquiv {n k ℓ t : ℕ} {v : Fin n → EuclideanSpace ℝ (Fin k)}
    {δ₀ : ℝ} (L : LayerSystem v δ₀ ℓ) (m : ℕ) (hm : m ≤ ℓ)
    (TI : Submodule ℝ (EuclideanSpace ℝ (Fin k))) :
    VotingSample L t ≃
      VotingSample ((L.take m hm).projectOnto TI) t ×
        (∀ j : {j : Fin ℓ // m ≤ j.val}, Fin t → {q : Fin n // q ∈ L.layer j.1}) where
  toFun s := (restrictProjectedSample L m hm TI s, fun j => s j.1)
  invFun pr j := if hj : j.val < m then pr.1 ⟨j.val, hj⟩ else pr.2 ⟨j, by omega⟩
  left_inv s := by
    funext ⟨jv, hjl⟩
    dsimp only
    by_cases hj : jv < m
    · simp only [hj, ↓reduceDIte]; rfl
    · simp only [hj, ↓reduceDIte]
  right_inv := fun ⟨a, b⟩ => Prod.ext
    (by
      funext ⟨rv, hrv⟩
      change (if hj : rv < m then a ⟨rv, hj⟩ else b ⟨⟨rv, lt_of_lt_of_le hrv hm⟩, by omega⟩) =
        a ⟨rv, hrv⟩
      simp only [hrv, ↓reduceDIte])
    (by
      funext ⟨⟨jv, hjl⟩, hj⟩
      dsimp only
      have hlt : ¬ jv < m := by dsimp only at hj; omega
      simp only [hlt, ↓reduceDIte])

/-- Lifting an average bound over `AllTauGood` on a projected prefix to `AllTauGood` on `L`. -/
private theorem sum_good_full_le_of_prefix {n k ℓ t : ℕ} {v : Fin n → EuclideanSpace ℝ (Fin k)}
    {δ₀ τ δ₁ B : ℝ} (L : LayerSystem v δ₀ ℓ) (m : ℕ) (hm : m ≤ ℓ)
    (TI : Submodule ℝ (EuclideanSpace ℝ (Fin k)))
    (hδ₁ : δ₁ < 1) (hB : 0 ≤ B)
    [hDecL : DecidablePred (AllTauGood L τ t)]
    [hDecP : DecidablePred (AllTauGood ((L.take m hm).projectOnto TI) τ t)]
    (hGoodProb : (1 - δ₁) * (Fintype.card (VotingSample L t) : ℝ) ≤
      ((Finset.univ.filter (AllTauGood L τ t)).card : ℝ))
    (g : VotingSample ((L.take m hm).projectOnto TI) t → ℝ) (hg : ∀ ω, 0 ≤ g ω)
    (hPrefix : ∑ ω ∈ Finset.univ.filter (AllTauGood ((L.take m hm).projectOnto TI) τ t), g ω ≤
      B * ((Finset.univ.filter (AllTauGood ((L.take m hm).projectOnto TI) τ t)).card : ℝ)) :
    ∑ s ∈ Finset.univ.filter (AllTauGood L τ t), g (restrictProjectedSample L m hm TI s) ≤
      (B / (1 - δ₁)) * ((Finset.univ.filter (AllTauGood L τ t)).card : ℝ) := by
  classical
  obtain rfl : hDecL = fun _ => Classical.propDecidable _ := Subsingleton.elim _ _
  obtain rfl : hDecP = fun _ => Classical.propDecidable _ := Subsingleton.elim _ _
  let Lp := (L.take m hm).projectOnto TI
  let Suffix := ∀ j : {j : Fin ℓ // m ≤ j.val}, Fin t → {q : Fin n // q ∈ L.layer j.1}
  let e : VotingSample L t ≃ VotingSample Lp t × Suffix := votingSamplePrefixEquiv L m hm TI
  let GoodL := Finset.univ.filter (AllTauGood L τ t)
  let GoodP := Finset.univ.filter (AllTauGood Lp τ t)
  have him : GoodL.image e ⊆ GoodP ×ˢ (Finset.univ : Finset Suffix) := by
    intro pr hpr
    obtain ⟨s, hsG, rfl⟩ := Finset.mem_image.1 hpr
    refine Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
    rw [allTauGood_iff]
    intro r
    exact isTauGoodLayer_starProjection TI
      (allTauGood_iff.1 (Finset.mem_filter.1 hsG).2 ⟨r.val, lt_of_lt_of_le r.isLt hm⟩)
  have h1 : ∑ s ∈ GoodL, g (restrictProjectedSample L m hm TI s) =
      ∑ pr ∈ GoodL.image e, g pr.1 := by
    rw [Finset.sum_image (fun _ _ _ _ h => e.injective h)]
    rfl
  have h2 : ∑ pr ∈ GoodL.image e, g pr.1 ≤
      ∑ pr ∈ GoodP ×ˢ (Finset.univ : Finset Suffix), g pr.1 :=
    Finset.sum_le_sum_of_subset_of_nonneg him (fun pr _ _ => hg pr.1)
  have h3 : ∑ pr ∈ GoodP ×ˢ (Finset.univ : Finset Suffix), g pr.1 =
      (∑ ω ∈ GoodP, g ω) * (Fintype.card Suffix : ℝ) := by
    rw [Finset.sum_product]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have h4 : (GoodP.card : ℝ) * (Fintype.card Suffix : ℝ) ≤
      (Fintype.card (VotingSample L t) : ℝ) := by
    have hcard := Fintype.card_congr e
    rw [Fintype.card_prod] at hcard
    have hP : GoodP.card ≤ Fintype.card (VotingSample Lp t) :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_univ)
    have hmul : GoodP.card * Fintype.card Suffix ≤ Fintype.card (VotingSample L t) := by
      rw [hcard]; exact Nat.mul_le_mul_right _ hP
    exact_mod_cast hmul
  have h1mPos : 0 < 1 - δ₁ := by linarith
  have h5 : (Fintype.card (VotingSample L t) : ℝ) ≤ (GoodL.card : ℝ) / (1 - δ₁) := by
    rw [le_div_iff₀ h1mPos]; linarith
  calc ∑ s ∈ GoodL, g (restrictProjectedSample L m hm TI s)
      ≤ (∑ ω ∈ GoodP, g ω) * (Fintype.card Suffix : ℝ) := h1.le.trans (h2.trans h3.le)
    _ ≤ (B * (GoodP.card : ℝ)) * (Fintype.card Suffix : ℝ) :=
        mul_le_mul_of_nonneg_right hPrefix (Nat.cast_nonneg _)
    _ = B * ((GoodP.card : ℝ) * (Fintype.card Suffix : ℝ)) := by ring
    _ ≤ B * (Fintype.card (VotingSample L t) : ℝ) := mul_le_mul_of_nonneg_left h4 hB
    _ ≤ B * ((GoodL.card : ℝ) / (1 - δ₁)) := mul_le_mul_of_nonneg_left h5 hB
    _ = (B / (1 - δ₁)) * (GoodL.card : ℝ) := by ring

/-- When `u ∈ TI` and `w ∈ TJ`,
`⟪u, w⟫ = ⟪(projectedSubspace TI TJ).starProjection u, TI.starProjection w⟫`. -/
theorem inner_eq_inner_proj_left {k : ℕ}
    (TI TJ : Submodule ℝ (EuclideanSpace ℝ (Fin k)))
    {u w : EuclideanSpace ℝ (Fin k)} (hu : u ∈ TI) (hw : w ∈ TJ) :
    ⟪u, w⟫_ℝ = ⟪(projectedSubspace TI TJ).starProjection u, TI.starProjection w⟫_ℝ := by
  let Tu := projectedSubspace TI TJ
  have hwProjMem : TI.starProjection w ∈ Tu := mem_projectedSubspace_iff.2 ⟨w, hw, rfl⟩
  have h1 : ⟪u, w⟫_ℝ = ⟪u, TI.starProjection w⟫_ℝ := by
    have horth : ⟪u, w - TI.starProjection w⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal' _ _).1 (Submodule.sub_starProjection_mem_orthogonal w) _ hu
    have hsp : w = TI.starProjection w + (w - TI.starProjection w) := by abel
    conv_lhs => rw [hsp]
    rw [inner_add_right, horth, add_zero]
  have h2 : ⟪u, TI.starProjection w⟫_ℝ = ⟪Tu.starProjection u, TI.starProjection w⟫_ℝ := by
    have horth : ⟪u - Tu.starProjection u, TI.starProjection w⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal' _ _).1 (Submodule.sub_starProjection_mem_orthogonal u) _ hwProjMem
    have hsp : u = Tu.starProjection u + (u - Tu.starProjection u) := by abel
    conv_lhs => rw [hsp]
    rw [inner_add_left, horth, add_zero]
  exact h1.trans h2

private theorem phase2_suf_alg (d₂ N b dC e g : ℝ) (hN : N ≠ 0) (hdC : dC ≠ 0) (he : e ≠ 0) :
    (2 * d₂ * N) * ((200 * b / (dC * N) / e) * g) = ((400 * d₂ / dC) / e) * b * g := by
  field_simp; ring

private theorem phase2_mist_alg (dR N e₁ dC g : ℝ) (hdR : dR ≠ 0) (hN : N ≠ 0) (hdC : dC ≠ 0) :
    (400 * e₁ / dC) * N * g / (dR / 2 * N) = (800 * e₁ / (dR * dC)) * g := by
  field_simp; ring

/-- Markov + union bound showing at least `(1 - ε₀ / 100)` of `GoodC` keep mistaken-row fractions
at most `δR / 2` in every layer `i` with `m i > 0`. -/
private theorem phase2_goodSmall_card_ge {Ω : Type*} {nR nC k ℓR ℓC : ℕ}
    {ε₀ δR δC δ₁ ε₁ opt : ℝ}
    {uStar : Fin nR → EuclideanSpace ℝ (Fin k)} {wStar : Fin nC → EuclideanSpace ℝ (Fin k)}
    (L_R : LayerDecomposition uStar δR ℓR) (L_C : LayerSystem wStar δC ℓC)
    (m : Fin ℓR → ℕ) (hmLe : ∀ i, m i ≤ ℓC)
    (GoodC : Finset Ω) (uTrans : Ω → Fin nR → EuclideanSpace ℝ (Fin k))
    (rowOpt : Fin nR → ℕ) (hSumRowOpt : (∑ p : Fin nR, (rowOpt p : ℝ)) = opt)
    (hoptNN : 0 ≤ opt) (hδR : 0 < δR) (hδC : 0 < δC) (hδ₁ltHalf : δ₁ < 1 / 2)
    (hε₁ : 0 < ε₁) (hMistakeBud : 800 * (ℓR : ℝ) * ε₁ / (δR * δC) ≤ ε₀ / 100)
    (hCleanSize : ∀ i (hmpos : 0 < m i),
      opt / ε₁ < ((L_R.layer i).card : ℝ) *
        ((L_C.layer ⟨m i - 1, by have := hmLe i; omega⟩).card : ℝ))
    [DecidableEq (EuclideanSpace ℝ (Fin k))]
    [DecidableRel (α := ℝ) (· ≤ ·)]
    (hMistRow : ∀ (i : Fin ℓR) (hm : 0 < m i), ∀ p ∈ L_R.layer i,
      ((GoodC.filter fun sC => uTrans sC p ≠ uStar p).card : ℝ) ≤
        (200 / (1 - δ₁)) * ((rowOpt p : ℝ) /
          (δC * ((L_C.layer ⟨m i - 1, by have := hmLe i; omega⟩).card : ℝ))) *
          (GoodC.card : ℝ)) :
    (1 - ε₀ / 100) * (GoodC.card : ℝ) ≤
      ((GoodC.filter fun sC => ∀ i : Fin ℓR, 0 < m i →
        (((L_R.layer i).filter fun p => uTrans sC p ≠ uStar p).card : ℝ) ≤
          (δR / 2) * ((L_R.layer i).card : ℝ)).card : ℝ) := by
  classical
  have h1mPos : 0 < 1 - δ₁ := by linarith
  let GoodSmall := GoodC.filter fun sC => ∀ i : Fin ℓR, 0 < m i →
    (((L_R.layer i).filter fun p => uTrans sC p ≠ uStar p).card : ℝ) ≤
      (δR / 2) * ((L_R.layer i).card : ℝ)
  let BadMist (i : Fin ℓR) : Finset Ω := GoodC.filter fun sC =>
    0 < m i ∧ (δR / 2) * ((L_R.layer i).card : ℝ) <
      (((L_R.layer i).filter fun p => uTrans sC p ≠ uStar p).card : ℝ)
  have hBadMistEach : ∀ i : Fin ℓR,
      ((BadMist i).card : ℝ) ≤ (800 * ε₁ / (δR * δC)) * (GoodC.card : ℝ) := by
    intro i
    by_cases hm : 0 < m i
    · have hNiPos : (0 : ℝ) < ((L_R.layer i).card : ℝ) :=
        Nat.cast_pos.2 (Finset.card_pos.2 (L_R.nonempty i))
      have hNjPos : (0 : ℝ) < ((L_C.layer ⟨m i - 1, by have := hmLe i; omega⟩).card : ℝ) :=
        Nat.cast_pos.2 (Finset.card_pos.2 (L_C.nonempty _))
      have hMarkov : (δR / 2) * ((L_R.layer i).card : ℝ) * ((BadMist i).card : ℝ) ≤
          ∑ sC ∈ GoodC, (((L_R.layer i).filter fun p => uTrans sC p ≠ uStar p).card : ℝ) := by
        calc (δR / 2) * ((L_R.layer i).card : ℝ) * ((BadMist i).card : ℝ)
            = ∑ _sC ∈ BadMist i, ((δR / 2) * ((L_R.layer i).card : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ sC ∈ BadMist i,
                (((L_R.layer i).filter fun p => uTrans sC p ≠ uStar p).card : ℝ) :=
              Finset.sum_le_sum fun sC hsC => (Finset.mem_filter.1 hsC).2.2.le
          _ ≤ ∑ sC ∈ GoodC,
                (((L_R.layer i).filter fun p => uTrans sC p ≠ uStar p).card : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => Nat.cast_nonneg _)
      have hSumMist :
          ∑ sC ∈ GoodC, (((L_R.layer i).filter fun p => uTrans sC p ≠ uStar p).card : ℝ) ≤
            (200 / (1 - δ₁)) * (opt /
              (δC * ((L_C.layer ⟨m i - 1, by have := hmLe i; omega⟩).card : ℝ))) *
              (GoodC.card : ℝ) := by
        have hswap :
            ∑ sC ∈ GoodC, (((L_R.layer i).filter fun p => uTrans sC p ≠ uStar p).card : ℝ) =
            ∑ p ∈ L_R.layer i, ((GoodC.filter fun sC => uTrans sC p ≠ uStar p).card : ℝ) := by
          simp_rw [Finset.card_filter, Nat.cast_sum]
          rw [Finset.sum_comm]
        rw [hswap]
        calc ∑ p ∈ L_R.layer i, ((GoodC.filter fun sC => uTrans sC p ≠ uStar p).card : ℝ)
            ≤ ∑ p ∈ L_R.layer i, ((200 / (1 - δ₁)) *
                ((rowOpt p : ℝ) /
                  (δC * ((L_C.layer ⟨m i - 1, by have := hmLe i; omega⟩).card : ℝ))) *
                (GoodC.card : ℝ)) := Finset.sum_le_sum fun p hp =>
                  (le_of_eq (congrArg (fun m : ℕ => (m : ℝ))
                    (congrArg Finset.card (Finset.filter_congr_decidable _ _ _)))).trans
                    (hMistRow i hm p hp)
          _ = (200 / (1 - δ₁)) * ((∑ p ∈ L_R.layer i, (rowOpt p : ℝ)) /
                (δC * ((L_C.layer ⟨m i - 1, by have := hmLe i; omega⟩).card : ℝ))) *
                (GoodC.card : ℝ) := by
              rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_div]
          _ ≤ (200 / (1 - δ₁)) * (opt /
                (δC * ((L_C.layer ⟨m i - 1, by have := hmLe i; omega⟩).card : ℝ))) *
                (GoodC.card : ℝ) := by
              have hSubOpt : ∑ p ∈ L_R.layer i, (rowOpt p : ℝ) ≤ opt := by
                rw [← hSumRowOpt]
                exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right hSubOpt (mul_pos hδC hNjPos).le) (by positivity))
                (Nat.cast_nonneg _)
      have hOptDiv : opt / ((L_C.layer ⟨m i - 1, by have := hmLe i; omega⟩).card : ℝ) ≤
          ε₁ * ((L_R.layer i).card : ℝ) := by
        rw [div_le_iff₀ hNjPos]
        have h1 := (div_lt_iff₀ hε₁).1 (hCleanSize i hm)
        exact h1.le.trans (le_of_eq (by ring))
      have h200 : 200 / (1 - δ₁) ≤ 400 := by
        rw [div_le_iff₀ h1mPos]; linarith only [hδ₁ltHalf]
      have hRhs : (200 / (1 - δ₁)) *
          (opt / (δC * ((L_C.layer ⟨m i - 1, by have := hmLe i; omega⟩).card : ℝ))) *
            (GoodC.card : ℝ) ≤
          (400 * ε₁ / δC) * ((L_R.layer i).card : ℝ) * (GoodC.card : ℝ) := by
        have hdiv : opt / (δC * ((L_C.layer ⟨m i - 1, by have := hmLe i; omega⟩).card : ℝ)) ≤
            (ε₁ / δC) * ((L_R.layer i).card : ℝ) := by
          rw [show opt / (δC * ((L_C.layer ⟨m i - 1, by have := hmLe i; omega⟩).card : ℝ)) =
              (opt / ((L_C.layer ⟨m i - 1, by have := hmLe i; omega⟩).card : ℝ)) / δC by ring,
            show (ε₁ / δC) * ((L_R.layer i).card : ℝ) =
              (ε₁ * ((L_R.layer i).card : ℝ)) / δC by ring]
          exact div_le_div_of_nonneg_right hOptDiv hδC.le
        have h1 := mul_le_mul h200 hdiv (div_nonneg hoptNN (mul_pos hδC hNjPos).le) (by norm_num)
        have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) GoodC.card)
        exact h2.trans (le_of_eq (by ring))
      have hDenPos : 0 < (δR / 2) * ((L_R.layer i).card : ℝ) := mul_pos (half_pos hδR) hNiPos
      have hFin := (le_div_iff₀' hDenPos).2 (hMarkov.trans (hSumMist.trans hRhs))
      exact hFin.trans (le_of_eq (phase2_mist_alg δR _ ε₁ δC _ hδR.ne' hNiPos.ne' hδC.ne'))
    · have hemp : BadMist i = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro _ _ h; exact hm h.1
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hε₁.le) (mul_pos hδR hδC).le)
        (Nat.cast_nonneg _)
  have hDiff : GoodC \ GoodSmall ⊆ (Finset.univ : Finset (Fin ℓR)).biUnion BadMist := by
    intro sC hsC
    obtain ⟨hsG, hnot⟩ := Finset.mem_sdiff.1 hsC
    have hnotP : ¬ ∀ i : Fin ℓR, 0 < m i →
        (((L_R.layer i).filter fun p => uTrans sC p ≠ uStar p).card : ℝ) ≤
          (δR / 2) * ((L_R.layer i).card : ℝ) :=
      fun h => hnot (Finset.mem_filter.2 ⟨hsG, h⟩)
    push Not at hnotP
    obtain ⟨i, hmi, hgt⟩ := hnotP
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_filter.2 ⟨hsG, hmi, hgt⟩⟩
  have hDiffCard : ((GoodC \ GoodSmall).card : ℝ) ≤ (ε₀ / 100) * (GoodC.card : ℝ) := by
    have hU : ((GoodC \ GoodSmall).card : ℝ) ≤ ∑ i : Fin ℓR, ((BadMist i).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hDiff).trans Finset.card_biUnion_le
    calc _ ≤ ∑ _i : Fin ℓR, ((800 * ε₁ / (δR * δC)) * (GoodC.card : ℝ)) :=
          hU.trans (Finset.sum_le_sum fun i _ => hBadMistEach i)
      _ = (800 * (ℓR : ℝ) * ε₁ / (δR * δC)) * (GoodC.card : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (ε₀ / 100) * (GoodC.card : ℝ) :=
          mul_le_mul_of_nonneg_right hMistakeBud (Nat.cast_nonneg _)
  have hAdd : (GoodSmall.card : ℝ) + ((GoodC \ GoodSmall).card : ℝ) = (GoodC.card : ℝ) := by
    have h1 : GoodSmall.card + (GoodC \ GoodSmall).card = GoodC.card := by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    exact_mod_cast h1
  have hRes : (1 - ε₀ / 100) * (GoodC.card : ℝ) ≤ (GoodSmall.card : ℝ) := by linarith
  refine hRes.trans (le_of_eq ?_)
  refine congrArg (fun m : ℕ => (m : ℝ)) (congrArg Finset.card ?_)
  ext sC
  simp only [GoodSmall, Finset.mem_filter]

private theorem phase2_pick_best_sample {Ω : Type*}
    (GoodC GoodSmall : Finset Ω) (hSub : GoodSmall ⊆ GoodC)
    (err : Ω → ℝ) (hErrNonneg : ∀ s, 0 ≤ err s)
    {ε₀ δ₁ τ δC δ₂ opt : ℝ} (hOpt : 0 ≤ opt) (hGoodPos : (0 : ℝ) < (GoodC.card : ℝ))
    (hGoodSmallCard : (1 - ε₀ / 100) * (GoodC.card : ℝ) ≤ (GoodSmall.card : ℝ))
    (hTotErr : ∑ s ∈ GoodC, err s ≤
      ((1 + ε₀ / 16 + 1000 * τ / δC + 400 * δ₂ / δC) / (1 - δ₁)) * opt * (GoodC.card : ℝ))
    (hε₀ : 0 < ε₀) (hε₀le : ε₀ ≤ 1 / 3) (hδ₁ : 0 < δ₁) (hδ₁le : δ₁ ≤ ε₀ / 200)
    (hτ0 : 0 ≤ τ) (hδC : 0 < δC) (hδ₂0 : 0 ≤ δ₂)
    (hτbud : 1000 * τ / δC ≤ ε₀ / 100) (hδ₂bud : 400 * δ₂ / δC ≤ ε₀ / 100) :
    ∃ s ∈ GoodSmall, err s ≤ (1 + ε₀ / 8) * opt := by
  have h1mPos : 0 < 1 - δ₁ := by linarith
  have hGoodSmallPos : (0 : ℝ) < (GoodSmall.card : ℝ) :=
    lt_of_lt_of_le (mul_pos (by linarith) hGoodPos) hGoodSmallCard
  have hGoodSmallNe : GoodSmall.Nonempty := Finset.card_pos.1 (Nat.cast_pos.1 hGoodSmallPos)
  have hSumSmall : ∑ s ∈ GoodSmall, err s ≤ ((1 + ε₀ / 8) * opt) * (GoodSmall.card : ℝ) := by
    have hSubSum : ∑ s ∈ GoodSmall, err s ≤ ∑ s ∈ GoodC, err s :=
      Finset.sum_le_sum_of_subset_of_nonneg hSub (fun s _ _ => hErrNonneg s)
    have hFactor : (1 + ε₀ / 16 + 1000 * τ / δC + 400 * δ₂ / δC) / (1 - δ₁) / (1 - ε₀ / 100) ≤
        1 + ε₀ / 8 := by
      have hnum : 1 + ε₀ / 16 + 1000 * τ / δC + 400 * δ₂ / δC ≤ 1 + 0.0825 * ε₀ := by linarith
      have hdenPos : 0 < (1 - δ₁) * (1 - ε₀ / 100) := mul_pos h1mPos (by linarith)
      have hdenGe : 1 - 0.015 * ε₀ ≤ (1 - δ₁) * (1 - ε₀ / 100) := by nlinarith
      have hprod : 1 + 0.0825 * ε₀ ≤ (1 + ε₀ / 8) * (1 - 0.015 * ε₀) := by nlinarith
      rw [div_div, div_le_iff₀ hdenPos]
      calc 1 + ε₀ / 16 + 1000 * τ / δC + 400 * δ₂ / δC
          ≤ 1 + 0.0825 * ε₀ := hnum
        _ ≤ (1 + ε₀ / 8) * (1 - 0.015 * ε₀) := hprod
        _ ≤ (1 + ε₀ / 8) * ((1 - δ₁) * (1 - ε₀ / 100)) :=
            mul_le_mul_of_nonneg_left hdenGe (by linarith)
    have hGoodCLe : (GoodC.card : ℝ) ≤ (GoodSmall.card : ℝ) / (1 - ε₀ / 100) := by
      rw [le_div_iff₀ (by linarith : 0 < 1 - ε₀ / 100)]; linarith
    have hC1nn : 0 ≤ (1 + ε₀ / 16 + 1000 * τ / δC + 400 * δ₂ / δC) / (1 - δ₁) * opt := by
      have h1 : 0 ≤ 1000 * τ / δC := div_nonneg (mul_nonneg (by norm_num) hτ0) hδC.le
      have h2 : 0 ≤ 400 * δ₂ / δC := div_nonneg (mul_nonneg (by norm_num) hδ₂0) hδC.le
      exact mul_nonneg (div_nonneg (by linarith) h1mPos.le) hOpt
    calc _ ≤ ((1 + ε₀ / 16 + 1000 * τ / δC + 400 * δ₂ / δC) / (1 - δ₁)) * opt * (GoodC.card : ℝ) :=
          hSubSum.trans hTotErr
      _ ≤ ((1 + ε₀ / 16 + 1000 * τ / δC + 400 * δ₂ / δC) / (1 - δ₁)) * opt *
            ((GoodSmall.card : ℝ) / (1 - ε₀ / 100)) :=
          mul_le_mul_of_nonneg_left hGoodCLe hC1nn
      _ = ((1 + ε₀ / 16 + 1000 * τ / δC + 400 * δ₂ / δC) / (1 - δ₁) / (1 - ε₀ / 100)) *
            opt * (GoodSmall.card : ℝ) := by ring
      _ ≤ (1 + ε₀ / 8) * opt * (GoodSmall.card : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFactor hOpt) (Nat.cast_nonneg _)
  obtain ⟨sStar, hsStarMem, hsStarMin⟩ := Finset.exists_min_image GoodSmall err hGoodSmallNe
  refine ⟨sStar, hsStarMem, ?_⟩
  have h1 : (GoodSmall.card : ℝ) * err sStar ≤ ((1 + ε₀ / 8) * opt) * (GoodSmall.card : ℝ) := by
    calc (GoodSmall.card : ℝ) * err sStar
        = ∑ _s ∈ GoodSmall, err sStar := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ s ∈ GoodSmall, err s := Finset.sum_le_sum fun s hs => hsStarMin s hs
      _ ≤ ((1 + ε₀ / 8) * opt) * (GoodSmall.card : ℝ) := hSumSmall
  exact le_of_mul_le_mul_right (by linarith) hGoodSmallPos

/-- Row-wise decomposition of `l0Error` for `EuclideanSpace` row/column vector families. -/
theorem l0Error_eq_sum_rows {nR nC k : ℕ} (A : Matrix (Fin nR) (Fin nC) ℝ)
    (u : Fin nR → EuclideanSpace ℝ (Fin k)) (w : Fin nC → EuclideanSpace ℝ (Fin k))
    [hDec : DecidableEq ℝ] :
    l0Error A (fun p => (u p).ofLp) (fun q => (w q).ofLp) =
      ∑ p : Fin nR, (Finset.univ.filter fun q : Fin nC => ⟪u p, w q⟫_ℝ ≠ A p q).card := by
  classical
  obtain rfl : hDec = fun _ _ => Classical.propDecidable _ := Subsingleton.elim _ _
  rw [l0Error_eq_card_filter A (fun p => (u p).ofLp) (fun q => (w q).ofLp),
    Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hdot : dotProduct (u p).ofLp (w q).ofLp = ⟪u p, w q⟫_ℝ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, mul_comm]
  change (if A p q ≠ dotProduct (u p).ofLp (w q).ofLp then 1 else 0) =
    if ⟪u p, w q⟫_ℝ ≠ A p q then 1 else 0
  rw [hdot]; simp only [ne_comm]

/-- Per-row expected-error and mistake-probability bounds for Phase 2 voting on a row whose
clean-hyperblock frontier `m_i > 0`. -/
private theorem phase2_single_row_bounds {nC k ℓC t₀ : ℕ}
    {ε₀ δC δ₁ τ δ₂ : ℝ} {wStar : Fin nC → EuclideanSpace ℝ (Fin k)}
    (L_C : LayerSystem wStar δC ℓC)
    (hCoverC : Finset.univ.biUnion L_C.layer = Finset.univ)
    (S_R : Submodule ℝ (EuclideanSpace ℝ (Fin k)))
    (mi : ℕ) (hm : 0 < mi) (hmLe : mi ≤ ℓC)
    (hSupersep : ∀ (hmlt : mi < ℓC),
      ((L_C.layer ⟨mi, hmlt⟩).card : ℝ) < δ₂ * ((L_C.layer ⟨mi - 1, by omega⟩).card : ℝ))
    (a : Fin nC → ℝ) (uStar_p : EuclideanSpace ℝ (Fin k)) (huStarMem : uStar_p ∈ S_R)
    (hε₀ : 0 < ε₀) (hδC : 0 < δC) (hδC1 : δC ≤ 1)
    (hδ₁ : 0 < δ₁) (hδ₁ltHalf : δ₁ < 1 / 2)
    (hτ0 : 0 ≤ τ) (hτlt : τ < δC / 100) (hδ₂0 : 0 ≤ δ₂)
    (htVote : votingSampleSize k mi δC (ε₀ / 16) ≤ t₀)
    (chooseVote_p : VotingSample ((L_C.take mi hmLe).projectOnto S_R) t₀ →
      EuclideanSpace ℝ (Fin k))
    (hChooseVote_p : ∀ ω, IsVotingMinimizer ((L_C.take mi hmLe).projectOnto S_R) hm a t₀ ω
      (chooseVote_p ω))
    (uTrans_p : VotingSample L_C t₀ → EuclideanSpace ℝ (Fin k))
    (huTransMem : ∀ sC, uTrans_p sC ∈ S_R)
    (huTransProj : ∀ sC,
      (projectedSubspace S_R (L_C.subspace ⟨mi - 1, by omega⟩)).starProjection (uTrans_p sC) =
        chooseVote_p (restrictProjectedSample L_C mi hmLe S_R sC))
    (huTransMatch : ∀ sC,
      chooseVote_p (restrictProjectedSample L_C mi hmLe S_R sC) =
        (projectedSubspace S_R (L_C.subspace ⟨mi - 1, by omega⟩)).starProjection uStar_p →
      uTrans_p sC = uStar_p)
    [DecidablePred (AllTauGood L_C τ t₀)]
    [DecidableEq ℝ]
    [DecidableEq (EuclideanSpace ℝ (Fin k))]
    (hGoodProb : (1 - δ₁) * (Fintype.card (VotingSample L_C t₀) : ℝ) ≤
      ((Finset.univ.filter (AllTauGood L_C τ t₀)).card : ℝ))
    [DecidablePred (AllTauGood ((L_C.take mi hmLe).projectOnto S_R) τ t₀)]
    (hPrefixGoodProb :
      (Fintype.card (VotingSample ((L_C.take mi hmLe).projectOnto S_R) t₀) : ℝ) / 2 ≤
        ((Finset.univ.filter
          (AllTauGood ((L_C.take mi hmLe).projectOnto S_R) τ t₀)).card : ℝ)) :
    let GoodC := Finset.univ.filter (AllTauGood L_C τ t₀)
    let rowOpt : ℕ := (Finset.univ.filter fun q : Fin nC => ⟪uStar_p, wStar q⟫_ℝ ≠ a q).card
    (∑ sC ∈ GoodC,
      ((Finset.univ.filter fun q : Fin nC => ⟪uTrans_p sC, wStar q⟫_ℝ ≠ a q).card : ℝ)) ≤
      ((1 + ε₀ / 16 + 1000 * τ / δC + 400 * δ₂ / δC) / (1 - δ₁)) *
        (rowOpt : ℝ) * (GoodC.card : ℝ) ∧
    ((GoodC.filter fun sC => uTrans_p sC ≠ uStar_p).card : ℝ) ≤
      (200 / (1 - δ₁)) * ((rowOpt : ℝ) /
        (δC * ((L_C.layer ⟨mi - 1, by omega⟩).card : ℝ))) * (GoodC.card : ℝ) := by
  classical
  intro GoodC rowOpt
  have h1mPos : 0 < 1 - δ₁ := by linarith
  let Lp := (L_C.take mi hmLe).projectOnto S_R
  let targetProj : EuclideanSpace ℝ (Fin k) :=
    (projectedSubspace S_R (L_C.subspace ⟨mi - 1, by omega⟩)).starProjection uStar_p
  have hxStarMem : targetProj ∈ Lp.subspace ⟨mi - 1, by omega⟩ :=
    Submodule.starProjection_apply_mem _ _
  have hBetaStarEq : ∀ j : Fin mi,
      betaLayer Lp a targetProj j =
        ((L_C.layer ⟨j.val, lt_of_lt_of_le j.isLt hmLe⟩).filter fun q =>
          ⟪uStar_p, wStar q⟫_ℝ ≠ a q).card := by
    intro j
    rw [betaLayer_eq_card_filter]
    congr 1; ext q
    simp only [Finset.mem_filter, Lp, LayerSystem.projectOnto_layer, LayerSystem.take_layer]
    refine and_congr_right fun hq => ?_
    have hwMem : wStar q ∈ L_C.subspace ⟨mi - 1, by omega⟩ :=
      L_C.subspace_mono (show ⟨j.val, lt_of_lt_of_le j.isLt hmLe⟩ ≤ ⟨mi - 1, by omega⟩ by
        change j.val ≤ mi - 1; omega) (L_C.mem_subspace _ q hq)
    have heq := inner_eq_inner_proj_left S_R (L_C.subspace ⟨mi - 1, by omega⟩) huStarMem hwMem
    simp only [targetProj, ← heq]
  let PreCols : Finset (Fin nC) :=
    (Finset.univ.filter fun j : Fin ℓC => j.val < mi).biUnion L_C.layer
  let SufCols : Finset (Fin nC) :=
    (Finset.univ.filter fun j : Fin ℓC => mi ≤ j.val).biUnion L_C.layer
  let optPre : ℕ := (PreCols.filter fun q => ⟪uStar_p, wStar q⟫_ℝ ≠ a q).card
  let optSuf : ℕ := (SufCols.filter fun q => ⟪uStar_p, wStar q⟫_ℝ ≠ a q).card
  have hBetaStarPre : betaTotal Lp a targetProj = optPre := by
    rw [betaTotal_eq_sum]
    have h1 : optPre = ∑ j ∈ Finset.univ.filter (fun j : Fin ℓC => j.val < mi),
        ((L_C.layer j).filter fun q => ⟪uStar_p, wStar q⟫_ℝ ≠ a q).card := by
      simp only [optPre, PreCols, Finset.filter_biUnion]
      rw [Finset.card_biUnion]
      intro j₁ _ j₂ _ hne
      exact (L_C.disjoint hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [h1]
    refine Finset.sum_bij (fun j _ => ⟨j.val, lt_of_lt_of_le j.isLt hmLe⟩) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, j.isLt⟩
    · intro j₁ _ j₂ _ h; exact Fin.ext (Fin.mk.inj h)
    · intro j hj
      exact ⟨⟨j.val, (Finset.mem_filter.1 hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro j _; exact hBetaStarEq j
  have hRowOptSplit : optPre + optSuf = rowOpt := by
    have hdisj : Disjoint PreCols SufCols := by
      rw [Finset.disjoint_biUnion_left]; intro j₁ hj₁
      rw [Finset.disjoint_biUnion_right]; intro j₂ hj₂
      exact L_C.disjoint fun heq => by
        have h1 := (Finset.mem_filter.1 hj₁).2
        have h2 := (Finset.mem_filter.1 hj₂).2
        rw [heq] at h1; omega
    have hun : PreCols ∪ SufCols = Finset.univ := by
      rw [← hCoverC]; ext q
      simp only [PreCols, SufCols, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro (⟨j, _, hq⟩ | ⟨j, _, hq⟩) <;> exact ⟨j, hq⟩
      · rintro ⟨j, hq⟩
        by_cases h : j.val < mi
        · exact Or.inl ⟨j, h, hq⟩
        · exact Or.inr ⟨j, by omega, hq⟩
    have hdisjF := hdisj.mono
      (Finset.filter_subset (fun q => ⟪uStar_p, wStar q⟫_ℝ ≠ a q) PreCols)
      (Finset.filter_subset (fun q => ⟪uStar_p, wStar q⟫_ℝ ≠ a q) SufCols)
    rw [← Finset.card_union_of_disjoint hdisjF, ← Finset.filter_union, hun]
  have hOptPreLe : (betaTotal Lp a targetProj : ℝ) ≤ (rowOpt : ℝ) := by
    rw [hBetaStarPre]; exact_mod_cast (by omega : optPre ≤ rowOpt)
  have hPtErr : ∀ sC : VotingSample L_C t₀,
      ((Finset.univ.filter fun q : Fin nC => ⟪uTrans_p sC, wStar q⟫_ℝ ≠ a q).card : ℝ) ≤
        (betaTotal Lp a (chooseVote_p (restrictProjectedSample L_C mi hmLe S_R sC)) : ℝ) +
        (optSuf : ℝ) +
        if chooseVote_p (restrictProjectedSample L_C mi hmLe S_R sC) ≠ targetProj
        then (SufCols.card : ℝ) else 0 := by
    intro sC
    have hpart : (Finset.univ.filter fun q : Fin nC => ⟪uTrans_p sC, wStar q⟫_ℝ ≠ a q).card =
        (PreCols.filter fun q => ⟪uTrans_p sC, wStar q⟫_ℝ ≠ a q).card +
        (SufCols.filter fun q => ⟪uTrans_p sC, wStar q⟫_ℝ ≠ a q).card := by
      have hdisj : Disjoint PreCols SufCols := by
        rw [Finset.disjoint_biUnion_left]; intro j₁ hj₁
        rw [Finset.disjoint_biUnion_right]; intro j₂ hj₂
        exact L_C.disjoint fun heq => by
          have h1 := (Finset.mem_filter.1 hj₁).2
          have h2 := (Finset.mem_filter.1 hj₂).2
          rw [heq] at h1; omega
      have hun : PreCols ∪ SufCols = Finset.univ := by
        rw [← hCoverC]; ext q
        simp only [PreCols, SufCols, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro (⟨j, _, hq⟩ | ⟨j, _, hq⟩) <;> exact ⟨j, hq⟩
        · rintro ⟨j, hq⟩
          by_cases h : j.val < mi
          · exact Or.inl ⟨j, h, hq⟩
          · exact Or.inr ⟨j, by omega, hq⟩
      rw [← hun, Finset.filter_union, Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have hPreEq : (PreCols.filter fun q => ⟪uTrans_p sC, wStar q⟫_ℝ ≠ a q).card =
        betaTotal Lp a (chooseVote_p (restrictProjectedSample L_C mi hmLe S_R sC)) := by
      rw [betaTotal_eq_sum]
      simp only [PreCols, Finset.filter_biUnion]
      rw [Finset.card_biUnion (fun j₁ _ j₂ _ hne =>
        (L_C.disjoint hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      refine (Finset.sum_bij (fun j _ => ⟨j.val, lt_of_lt_of_le j.isLt hmLe⟩)
        (fun j _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, j.isLt⟩)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun j hj => ⟨⟨j.val, (Finset.mem_filter.1 hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun j _ => ?_)).symm
      rw [betaLayer_eq_card_filter]
      congr 1; ext q
      simp only [Finset.mem_filter, Lp, LayerSystem.projectOnto_layer, LayerSystem.take_layer]
      refine and_congr_right fun hq => ?_
      have hwMem : wStar q ∈ L_C.subspace ⟨mi - 1, by omega⟩ :=
        L_C.subspace_mono (show ⟨j.val, lt_of_lt_of_le j.isLt hmLe⟩ ≤ ⟨mi - 1, by omega⟩ by
          change j.val ≤ mi - 1; omega) (L_C.mem_subspace _ q hq)
      have hproj := inner_eq_inner_proj_left S_R (L_C.subspace ⟨mi - 1, by omega⟩)
        (huTransMem sC) hwMem
      rw [hproj, huTransProj sC]
    have hSufLe : ((SufCols.filter fun q => ⟪uTrans_p sC, wStar q⟫_ℝ ≠ a q).card : ℝ) ≤
        (optSuf : ℝ) +
        if chooseVote_p (restrictProjectedSample L_C mi hmLe S_R sC) ≠ targetProj
        then (SufCols.card : ℝ) else 0 := by
      split_ifs with hne
      · have h1R : ((SufCols.filter fun q => ⟪uTrans_p sC, wStar q⟫_ℝ ≠ a q).card : ℝ) ≤
            (SufCols.card : ℝ) := Nat.cast_le.2 (Finset.card_filter_le _ _)
        linarith [Nat.cast_nonneg (α := ℝ) optSuf]
      · push Not at hne
        rw [huTransMatch sC hne, add_zero]
    have hpartR : ((Finset.univ.filter fun q : Fin nC => ⟪uTrans_p sC, wStar q⟫_ℝ ≠ a q).card : ℝ) =
        ((PreCols.filter fun q => ⟪uTrans_p sC, wStar q⟫_ℝ ≠ a q).card : ℝ) +
        ((SufCols.filter fun q => ⟪uTrans_p sC, wStar q⟫_ℝ ≠ a q).card : ℝ) := by
      exact_mod_cast hpart
    rw [hpartR, hPreEq]
    linarith
  have hSufCard : (SufCols.card : ℝ) ≤ 2 * δ₂ * ((L_C.layer ⟨mi - 1, by omega⟩).card : ℝ) := by
    by_cases hmlt : mi < ℓC
    · let fm : Fin ℓC := ⟨mi, hmlt⟩
      have hcardEq : (SufCols.card : ℝ) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin ℓC => fm ≤ j), ((L_C.layer j).card : ℝ) := by
        have hnat : SufCols.card =
            ∑ j ∈ Finset.univ.filter (fun j : Fin ℓC => mi ≤ j.val), (L_C.layer j).card :=
          Finset.card_biUnion fun j₁ _ j₂ _ hne => L_C.disjoint hne
        rw [hnat, Nat.cast_sum]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext j; simp [fm, Fin.le_def]
      rw [hcardEq]
      calc ∑ j ∈ Finset.univ.filter (fun j : Fin ℓC => fm ≤ j), ((L_C.layer j).card : ℝ)
          ≤ 2 * ((L_C.layer fm).card : ℝ) := sum_layer_card_ge_le L_C fm
        _ ≤ 2 * (δ₂ * ((L_C.layer ⟨mi - 1, by omega⟩).card : ℝ)) :=
            mul_le_mul_of_nonneg_left (hSupersep hmlt).le (by norm_num)
        _ = _ := by ring
    · have hemp : SufCols = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro q hq
        obtain ⟨j, hj, _⟩ := Finset.mem_biUnion.1 hq
        have h1 := (Finset.mem_filter.1 hj).2
        omega
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      positivity
  have hV1 := voting_mistake_prob_le Lp hm a targetProj hδC hδC1 hτlt (by positivity : 0 < ε₀ / 16)
    hxStarMem chooseVote_p hChooseVote_p hPrefixGoodProb htVote
  have hV2 := voting_expected_error_le Lp hm a targetProj hδC hδC1 hτ0 hτlt
    (by positivity : 0 < ε₀ / 16) hxStarMem chooseVote_p hChooseVote_p hPrefixGoodProb htVote
  have hLiftErr := sum_good_full_le_of_prefix L_C mi hmLe S_R
    (by linarith) (by positivity) hGoodProb
    (fun ω => (betaTotal Lp a (chooseVote_p ω) : ℝ))
    (fun _ => Nat.cast_nonneg _) hV2
  have hLiftMist :
      ∑ sC ∈ GoodC, (if chooseVote_p (restrictProjectedSample L_C mi hmLe S_R sC) ≠ targetProj
          then (1 : ℝ) else 0) ≤
        (200 * (betaTotal Lp a targetProj : ℝ) /
          (δC * ((L_C.layer ⟨mi - 1, by omega⟩).card : ℝ)) / (1 - δ₁)) * (GoodC.card : ℝ) := by
    have hV1sum : ∑ ω ∈ Finset.univ.filter (AllTauGood Lp τ t₀),
        (if chooseVote_p ω ≠ targetProj then (1 : ℝ) else 0) ≤
        (200 * (betaTotal Lp a targetProj : ℝ) /
          (δC * ((Lp.layer ⟨mi - 1, by omega⟩).card : ℝ))) *
          ((Finset.univ.filter (AllTauGood Lp τ t₀)).card : ℝ) := by
      rw [Finset.sum_boole]; exact hV1
    exact sum_good_full_le_of_prefix L_C mi hmLe S_R (by linarith) (by positivity) hGoodProb
      (fun ω => if chooseVote_p ω ≠ targetProj then (1 : ℝ) else 0)
      (fun _ => by split_ifs <;> norm_num) hV1sum
  refine ⟨?_, ?_⟩
  · have hSumPt := Finset.sum_le_sum fun sC (_ : sC ∈ GoodC) => hPtErr sC
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hSumPt
    have hMistSuf :
        ∑ sC ∈ GoodC, (if chooseVote_p (restrictProjectedSample L_C mi hmLe S_R sC) ≠ targetProj
            then (SufCols.card : ℝ) else 0) ≤
          ((400 * δ₂ / δC) / (1 - δ₁)) * (rowOpt : ℝ) * (GoodC.card : ℝ) := by
      have hrew : ∑ sC ∈ GoodC,
          (if chooseVote_p (restrictProjectedSample L_C mi hmLe S_R sC) ≠ targetProj
            then (SufCols.card : ℝ) else 0) =
          (SufCols.card : ℝ) * ∑ sC ∈ GoodC,
            (if chooseVote_p (restrictProjectedSample L_C mi hmLe S_R sC) ≠ targetProj
              then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun sC _ => by split_ifs <;> ring
      rw [hrew]
      have hNpos : (0 : ℝ) < ((L_C.layer ⟨mi - 1, by omega⟩).card : ℝ) :=
        Nat.cast_pos.2 (Finset.card_pos.2 (L_C.nonempty _))
      calc (SufCols.card : ℝ) * _
          ≤ (2 * δ₂ * ((L_C.layer ⟨mi - 1, by omega⟩).card : ℝ)) *
              ((200 * (betaTotal Lp a targetProj : ℝ) /
                (δC * ((L_C.layer ⟨mi - 1, by omega⟩).card : ℝ)) / (1 - δ₁)) *
                (GoodC.card : ℝ)) :=
            mul_le_mul hSufCard hLiftMist
              (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (by positivity)
        _ = ((400 * δ₂ / δC) / (1 - δ₁)) * (betaTotal Lp a targetProj : ℝ) * (GoodC.card : ℝ) :=
            phase2_suf_alg δ₂ _ _ δC (1 - δ₁) _ hNpos.ne' hδC.ne' h1mPos.ne'
        _ ≤ ((400 * δ₂ / δC) / (1 - δ₁)) * (rowOpt : ℝ) * (GoodC.card : ℝ) := by
            have hcoeff : 0 ≤ (400 * δ₂ / δC) / (1 - δ₁) := by positivity
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hOptPreLe hcoeff) (Nat.cast_nonneg _)
    have hSufOne : (GoodC.card : ℝ) * (optSuf : ℝ) ≤
        ((1 + ε₀ / 16 + 1000 * τ / δC) / (1 - δ₁)) * (optSuf : ℝ) * (GoodC.card : ℝ) := by
      have hge1 : 1 ≤ (1 + ε₀ / 16 + 1000 * τ / δC) / (1 - δ₁) := by
        rw [one_le_div h1mPos]
        have : 0 ≤ 1000 * τ / δC := by positivity
        linarith
      have hmul := mul_le_mul_of_nonneg_right hge1
        (mul_nonneg (Nat.cast_nonneg (α := ℝ) optSuf) (Nat.cast_nonneg (α := ℝ) GoodC.card))
      linarith
    have hSplitR : (optPre : ℝ) + (optSuf : ℝ) = (rowOpt : ℝ) := by
      rw [← Nat.cast_add, hRowOptSplit]
    rw [hBetaStarPre] at hLiftErr
    have hLiftErr' : ∑ sC ∈ GoodC,
        (betaTotal Lp a (chooseVote_p (restrictProjectedSample L_C mi hmLe S_R sC)) : ℝ) ≤
        ((1 + ε₀ / 16 + 1000 * τ / δC) / (1 - δ₁)) * (optPre : ℝ) * (GoodC.card : ℝ) := by
      simpa only [mul_div_right_comm] using hLiftErr
    have hcomb : ((1 + ε₀ / 16 + 1000 * τ / δC) / (1 - δ₁)) * (optPre : ℝ) * (GoodC.card : ℝ) +
        ((1 + ε₀ / 16 + 1000 * τ / δC) / (1 - δ₁)) * (optSuf : ℝ) * (GoodC.card : ℝ) +
        ((400 * δ₂ / δC) / (1 - δ₁)) * (rowOpt : ℝ) * (GoodC.card : ℝ) =
        ((1 + ε₀ / 16 + 1000 * τ / δC + 400 * δ₂ / δC) / (1 - δ₁)) *
          (rowOpt : ℝ) * (GoodC.card : ℝ) := by
      rw [← hSplitR]; ring
    linarith only [hSumPt, hLiftErr', hSufOne, hMistSuf, hcomb]
  · have hsub : GoodC.filter (fun sC => uTrans_p sC ≠ uStar_p) ⊆
        GoodC.filter (fun sC =>
          chooseVote_p (restrictProjectedSample L_C mi hmLe S_R sC) ≠ targetProj) := by
      intro sC hsC
      obtain ⟨hsG, hne⟩ := Finset.mem_filter.1 hsC
      exact Finset.mem_filter.2 ⟨hsG, fun heq => hne (huTransMatch sC heq)⟩
    have hcardLe : ((GoodC.filter fun sC => uTrans_p sC ≠ uStar_p).card : ℝ) ≤
        ∑ sC ∈ GoodC, (if chooseVote_p (restrictProjectedSample L_C mi hmLe S_R sC) ≠ targetProj
          then (1 : ℝ) else 0) := by
      rw [Finset.sum_boole]; exact Nat.cast_le.2 (Finset.card_le_card hsub)
    refine hcardLe.trans (hLiftMist.trans ?_)
    have h1 : 200 * (betaTotal Lp a targetProj : ℝ) /
        (δC * ((L_C.layer ⟨mi - 1, by omega⟩).card : ℝ)) / (1 - δ₁) ≤
        (200 / (1 - δ₁)) * ((rowOpt : ℝ) /
          (δC * ((L_C.layer ⟨mi - 1, by omega⟩).card : ℝ))) := by
      have hNpos : (0 : ℝ) < ((L_C.layer ⟨mi - 1, by omega⟩).card : ℝ) :=
        Nat.cast_pos.2 (Finset.card_pos.2 (L_C.nonempty _))
      have hdiv := div_le_div_of_nonneg_right hOptPreLe (mul_pos hδC hNpos).le
      have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 200 / (1 - δ₁))
      have hl : 200 * (betaTotal Lp a targetProj : ℝ) /
          (δC * ((L_C.layer ⟨mi - 1, by omega⟩).card : ℝ)) / (1 - δ₁) =
          200 / (1 - δ₁) * ((betaTotal Lp a targetProj : ℝ) /
            (δC * ((L_C.layer ⟨mi - 1, by omega⟩).card : ℝ))) := by ring
      linarith
    exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)

/-- **Phase 2 one-sided voting (`main.tex:1046–1125`)**: given a row layer decomposition `L_R` and
column layer system `L_C` covering `Fin nC` with clean-hyperblock frontiers `m : Fin ℓR → ℕ`, there
exists a `τ`-good column sample `sC` and row-wise Phase-2 voting minimizers `uVote p i` such that
the transformed row vectors `u₁`:
1. stay in `L_R.subspace i` for every `p ∈ L_R.layer i`,
2. project to `uVote p i` on `projectedSubspace (L_R.subspace i) (L_C.subspace (m i - 1))`,
3. increase `l0Error` by at most a `(1 + ε₀ / 8)` factor, and
4. modify at most a `δR / 2` fraction of rows in every layer `i`. -/
theorem exists_phase2_row_voted {nR nC k ℓR ℓC t₀ : ℕ}
    {ε₀ δR δC δ₁ τ ε₁ δ₂ : ℝ}
    (A : Matrix (Fin nR) (Fin nC) ℝ)
    (uStar : Fin nR → EuclideanSpace ℝ (Fin k)) (wStar : Fin nC → EuclideanSpace ℝ (Fin k))
    (L_R : LayerDecomposition uStar δR ℓR) (L_C : LayerSystem wStar δC ℓC)
    (hCoverC : Finset.univ.biUnion L_C.layer = Finset.univ)
    (m : Fin ℓR → ℕ) (hmLe : ∀ i, m i ≤ ℓC)
    (hSupersep : ∀ i (hmpos : 0 < m i) (hmlt : m i < ℓC),
      ((L_C.layer ⟨m i, hmlt⟩).card : ℝ) < δ₂ * ((L_C.layer ⟨m i - 1, by omega⟩).card : ℝ))
    (hCleanSize : ∀ i (hmpos : 0 < m i),
      (l0Error A (fun p => (uStar p).ofLp) (fun q => (wStar q).ofLp) : ℝ) / ε₁ <
        ((L_R.layer i).card : ℝ) *
          ((L_C.layer ⟨m i - 1, by have := hmLe i; omega⟩).card : ℝ))
    (hε₀ : 0 < ε₀) (hε₀le : ε₀ ≤ 1 / 3)
    (hδR : 0 < δR) (hδC : 0 < δC) (hδC1 : δC ≤ 1)
    (hδ₁ : 0 < δ₁) (hδ₁le : δ₁ ≤ ε₀ / 200)
    (hτ0 : 0 ≤ τ) (hτlt : τ < δC / 100) (hτbud : 1000 * τ / δC ≤ ε₀ / 100)
    (hε₁ : 0 < ε₁) (hδ₂0 : 0 ≤ δ₂) (hδ₂bud : 400 * δ₂ / δC ≤ ε₀ / 100)
    (hMistakeBud : 800 * (ℓR : ℝ) * ε₁ / (δR * δC) ≤ ε₀ / 100)
    (htVote : ∀ i, 0 < m i → votingSampleSize k (m i) δC (ε₀ / 16) ≤ t₀)
    [DecidablePred (AllTauGood L_C τ t₀)]
    [DecidableEq (EuclideanSpace ℝ (Fin k))]
    (hGoodProb : (1 - δ₁) * (Fintype.card (VotingSample L_C t₀) : ℝ) ≤
      ((Finset.univ.filter (AllTauGood L_C τ t₀)).card : ℝ)) :
    ∃ (sC : VotingSample L_C t₀) (uVote : Fin nR → Fin ℓR → EuclideanSpace ℝ (Fin k))
      (u₁ : Fin nR → EuclideanSpace ℝ (Fin k)),
      AllTauGood L_C τ t₀ sC ∧
      (∀ i (hm : 0 < m i) p,
        IsVotingMinimizer ((L_C.take (m i) (hmLe i)).projectOnto (L_R.subspace i)) hm
          (fun q => A p q) t₀ (restrictProjectedSample L_C (m i) (hmLe i) (L_R.subspace i) sC)
          (uVote p i)) ∧
      (∀ i, ∀ p ∈ L_R.layer i, u₁ p ∈ L_R.subspace i) ∧
      (∀ i (hm : 0 < m i), ∀ p ∈ L_R.layer i,
        (projectedSubspace (L_R.subspace i)
          (L_C.subspace ⟨m i - 1, by have := hmLe i; omega⟩)).starProjection
          (u₁ p) = uVote p i) ∧
      (l0Error A (fun p => (u₁ p).ofLp) (fun q => (wStar q).ofLp) : ℝ) ≤
        (1 + ε₀ / 8) * (l0Error A (fun p => (uStar p).ofLp) (fun q => (wStar q).ofLp) : ℝ) ∧
      (∀ i,
        (((L_R.layer i).filter fun p => u₁ p ≠ uStar p).card : ℝ) ≤
          (δR / 2) * ((L_R.layer i).card : ℝ)) := by
  classical
  have : Nonempty (VotingSample L_C t₀) :=
    ⟨fun j _ => ⟨(L_C.nonempty j).choose, (L_C.nonempty j).choose_spec⟩⟩
  let opt : ℝ := (l0Error A (fun p => (uStar p).ofLp) (fun q => (wStar q).ofLp) : ℝ)
  let GoodC := Finset.univ.filter (AllTauGood L_C τ t₀)
  have hδ₁ltHalf : δ₁ < 1 / 2 := by linarith
  have h1mPos : 0 < 1 - δ₁ := by linarith
  have hGoodPos : (0 : ℝ) < (GoodC.card : ℝ) := by
    have hcardPos : (0 : ℝ) < (Fintype.card (VotingSample L_C t₀) : ℝ) :=
      Nat.cast_pos.2 Fintype.card_pos
    nlinarith
  -- For each row `p : Fin nR`, find its unique row layer `rowLayer p : Fin ℓR`.
  have hRowMem : ∀ p : Fin nR, ∃ i : Fin ℓR, p ∈ L_R.layer i := by
    intro p
    have hp : p ∈ Finset.univ.biUnion L_R.layer := L_R.cover.symm ▸ Finset.mem_univ p
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 hp
    exact ⟨i, hi⟩
  let rowLayer (p : Fin nR) : Fin ℓR := Classical.choose (hRowMem p)
  have hRowLayer_mem : ∀ p : Fin nR, p ∈ L_R.layer (rowLayer p) :=
    fun p => Classical.choose_spec (hRowMem p)
  have hRowLayer_eq : ∀ {i : Fin ℓR} {p : Fin nR}, p ∈ L_R.layer i → rowLayer p = i := by
    intro i p hp
    by_contra hne
    exact Finset.disjoint_left.1 (L_R.disjoint hne) (hRowLayer_mem p) hp
  -- For each `(p, i)` with `0 < m i` and each prefix sample `ω`, pick a voting minimizer.
  let chooseVote (p : Fin nR) (i : Fin ℓR) (hm : 0 < m i)
      (ω : VotingSample ((L_C.take (m i) (hmLe i)).projectOnto (L_R.subspace i)) t₀) :
      EuclideanSpace ℝ (Fin k) :=
    Classical.choose (exists_voting_minimizer
      ((L_C.take (m i) (hmLe i)).projectOnto (L_R.subspace i)) hm (fun q => A p q) t₀ ω)
  have hChooseVote : ∀ p i (hm : 0 < m i) ω,
      IsVotingMinimizer ((L_C.take (m i) (hmLe i)).projectOnto (L_R.subspace i)) hm
        (fun q => A p q) t₀ ω (chooseVote p i hm ω) :=
    fun p i hm ω => Classical.choose_spec (exists_voting_minimizer _ hm _ t₀ ω)
  let voteOf (sC : VotingSample L_C t₀) (p : Fin nR) (i : Fin ℓR) : EuclideanSpace ℝ (Fin k) :=
    if hm : 0 < m i then
      chooseVote p i hm (restrictProjectedSample L_C (m i) (hmLe i) (L_R.subspace i) sC)
    else 0
  let targetProj (p : Fin nR) (i : Fin ℓR) (hm : 0 < m i) : EuclideanSpace ℝ (Fin k) :=
    (projectedSubspace (L_R.subspace i)
      (L_C.subspace ⟨m i - 1, by have := hmLe i; omega⟩)).starProjection (uStar p)
  let uTrans (sC : VotingSample L_C t₀) (p : Fin nR) : EuclideanSpace ℝ (Fin k) :=
    let i := rowLayer p
    if hm : 0 < m i then
      if voteOf sC p i = targetProj p i hm then uStar p else voteOf sC p i
    else uStar p
  -- Check invariants (1) and (2) for `uTrans sC`.
  have huTransMem : ∀ sC i, ∀ p ∈ L_R.layer i, uTrans sC p ∈ L_R.subspace i := by
    intro sC i p hp
    have hi : rowLayer p = i := hRowLayer_eq hp
    dsimp only [uTrans]
    rw [hi]
    split_ifs with hm heq
    · exact L_R.mem_subspace i p hp
    · have hmin := (isVotingMinimizer_iff.1 (hChooseVote p i hm
          (restrictProjectedSample L_C (m i) (hmLe i) (L_R.subspace i) sC))).1
      have hv : voteOf sC p i ∈ projectedSubspace (L_R.subspace i)
          (L_C.subspace ⟨m i - 1, by have := hmLe i; omega⟩) := by
        simpa [voteOf, hm, LayerSystem.projectOnto_subspace, LayerSystem.take_subspace] using hmin
      exact projectedSubspace_le_left _ _ hv
    · exact L_R.mem_subspace i p hp
  have huTransProj : ∀ sC i (hm : 0 < m i), ∀ p ∈ L_R.layer i,
      (projectedSubspace (L_R.subspace i)
        (L_C.subspace ⟨m i - 1, by have := hmLe i; omega⟩)).starProjection
        (uTrans sC p) = voteOf sC p i := by
    intro sC i hm p hp
    have hi : rowLayer p = i := hRowLayer_eq hp
    dsimp only [uTrans]
    rw [hi]; simp only [hm, ↓reduceDIte]
    split_ifs with heq
    · exact heq.symm
    · have hmin := (isVotingMinimizer_iff.1 (hChooseVote p i hm
          (restrictProjectedSample L_C (m i) (hmLe i) (L_R.subspace i) sC))).1
      have hv : voteOf sC p i ∈ projectedSubspace (L_R.subspace i)
          (L_C.subspace ⟨m i - 1, by have := hmLe i; omega⟩) := by
        simpa [voteOf, hm, LayerSystem.projectOnto_subspace, LayerSystem.take_subspace] using hmin
      exact Submodule.starProjection_eq_self_iff.2 hv
  -- Row-wise original error `rowOpt p := |{q | ⟪uStar p, wStar q⟫ ≠ A p q}|`.
  let rowOpt (p : Fin nR) : ℕ :=
    (Finset.univ.filter fun q : Fin nC => ⟪uStar p, wStar q⟫_ℝ ≠ A p q).card
  have hSumRowOpt : (∑ p : Fin nR, (rowOpt p : ℝ)) = opt := by
    have hnat : ∑ p : Fin nR, rowOpt p =
        l0Error A (fun p => (uStar p).ofLp) (fun q => (wStar q).ofLp) :=
      (l0Error_eq_sum_rows A uStar wStar).symm
    rw [← Nat.cast_sum, hnat]
  -- Prefix `AllTauGood` probability is at least `1/2` for every `(i, hm)`.
  have hPrefixGoodProb : ∀ i (hm : 0 < m i),
      let Lp := (L_C.take (m i) (hmLe i)).projectOnto (L_R.subspace i)
      (Fintype.card (VotingSample Lp t₀) : ℝ) / 2 ≤
        ((Finset.univ.filter (AllTauGood Lp τ t₀)).card : ℝ) := by
    intro i hm Lp
    let Suffix := ∀ j : {j : Fin ℓC // m i ≤ j.val}, Fin t₀ → {q : Fin nC // q ∈ L_C.layer j.1}
    have : Nonempty Suffix :=
      ⟨fun j _ => ⟨(L_C.nonempty j.1).choose, (L_C.nonempty j.1).choose_spec⟩⟩
    let e : VotingSample L_C t₀ ≃ VotingSample Lp t₀ × Suffix :=
      votingSamplePrefixEquiv L_C (m i) (hmLe i) (L_R.subspace i)
    have hsub : GoodC.image e ⊆ (Finset.univ.filter (AllTauGood Lp τ t₀)) ×ˢ Finset.univ := by
      intro pr hpr
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hpr
      refine Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
      rw [allTauGood_iff]; intro r
      exact isTauGoodLayer_starProjection _
        (allTauGood_iff.1 (Finset.mem_filter.1 hs).2 ⟨r.val, lt_of_lt_of_le r.isLt (hmLe i)⟩)
    have hcardLe : (GoodC.card : ℝ) ≤
        ((Finset.univ.filter (AllTauGood Lp τ t₀)).card : ℝ) * (Fintype.card Suffix : ℝ) := by
      have h1 : GoodC.card ≤
          (Finset.univ.filter (AllTauGood Lp τ t₀)).card * Fintype.card Suffix := by
        have h2 := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ e.injective, Finset.card_product,
          Finset.card_univ] at h2
        exact h2
      exact_mod_cast h1
    have htot : (Fintype.card (VotingSample L_C t₀) : ℝ) =
        (Fintype.card (VotingSample Lp t₀) : ℝ) * (Fintype.card Suffix : ℝ) := by
      have := Fintype.card_congr e; rw [Fintype.card_prod] at this; exact_mod_cast this
    have hSufPos : (0 : ℝ) < (Fintype.card Suffix : ℝ) := Nat.cast_pos.2 Fintype.card_pos
    have hhalf : (1 / 2 : ℝ) * ((Fintype.card (VotingSample Lp t₀) : ℝ) *
        (Fintype.card Suffix : ℝ)) ≤
        ((Finset.univ.filter (AllTauGood Lp τ t₀)).card : ℝ) * (Fintype.card Suffix : ℝ) := by
      have : (1 / 2 : ℝ) * (Fintype.card (VotingSample L_C t₀) : ℝ) ≤ (GoodC.card : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (VotingSample L_C t₀))]
      linarith
    have := le_of_mul_le_mul_right (by linarith :
      ((Fintype.card (VotingSample Lp t₀) : ℝ) / 2) * (Fintype.card Suffix : ℝ) ≤
      ((Finset.univ.filter (AllTauGood Lp τ t₀)).card : ℝ) * (Fintype.card Suffix : ℝ)) hSufPos
    exact this
  -- Per-row expected error and mistake probability bounds summed over `GoodC`.
  have hRowBounds : ∀ p : Fin nR,
      let i := rowLayer p
      (∑ sC ∈ GoodC,
        ((Finset.univ.filter fun q : Fin nC => ⟪uTrans sC p, wStar q⟫_ℝ ≠ A p q).card : ℝ)) ≤
        ((1 + ε₀ / 16 + 1000 * τ / δC + 400 * δ₂ / δC) / (1 - δ₁)) *
          (rowOpt p : ℝ) * (GoodC.card : ℝ) ∧
      ∀ (hm : 0 < m i),
        ((GoodC.filter fun sC => uTrans sC p ≠ uStar p).card : ℝ) ≤
          (200 / (1 - δ₁)) * ((rowOpt p : ℝ) /
            (δC * ((L_C.layer ⟨m i - 1, by have := hmLe i; omega⟩).card : ℝ))) *
            (GoodC.card : ℝ) := by
    intro p i
    by_cases hm : 0 < m i
    · have hB := phase2_single_row_bounds L_C hCoverC (L_R.subspace i) (m i) hm (hmLe i)
        (hSupersep i hm) (fun q => A p q) (uStar p) (L_R.mem_subspace i p (hRowLayer_mem p))
        hε₀ hδC hδC1 hδ₁ hδ₁ltHalf hτ0 hτlt hδ₂0 (htVote i hm)
        (chooseVote p i hm) (hChooseVote p i hm) (fun sC => uTrans sC p)
        (fun sC => huTransMem sC i p (hRowLayer_mem p))
        (fun sC => by
          have h1 := huTransProj sC i hm p (hRowLayer_mem p)
          simpa only [voteOf, hm, ↓reduceDIte] using h1)
        (fun sC hmatch => by
          change (if hm' : 0 < m i then
            if voteOf sC p i = targetProj p i hm' then uStar p else voteOf sC p i
            else uStar p) = uStar p
          simp only [hm, ↓reduceDIte]
          have hvEq : voteOf sC p i = targetProj p i hm := by
            simpa only [voteOf, hm, ↓reduceDIte] using hmatch
          simp only [hvEq, ↓reduceIte])
        hGoodProb (hPrefixGoodProb i hm)
      exact ⟨hB.1, fun _ => hB.2⟩
    · -- When `m i = 0`, `uTrans sC p = uStar p` unchanged!
      refine ⟨?_, fun hm' => absurd hm' hm⟩
      have heq : ∀ sC, uTrans sC p = uStar p := by
        intro sC
        change (if hm' : 0 < m i then
          if voteOf sC p i = targetProj p i hm' then uStar p else voteOf sC p i
          else uStar p) = uStar p
        simp only [hm, ↓reduceDIte]
      simp_rw [heq, Finset.sum_const, nsmul_eq_mul]
      have hge1 : 1 ≤ (1 + ε₀ / 16 + 1000 * τ / δC + 400 * δ₂ / δC) / (1 - δ₁) := by
        rw [one_le_div h1mPos]
        have : 0 ≤ 1000 * τ / δC := by positivity
        have : 0 ≤ 400 * δ₂ / δC := by positivity
        linarith
      have hmul := mul_le_mul_of_nonneg_right hge1
        (mul_nonneg (Nat.cast_nonneg (α := ℝ) (rowOpt p)) (Nat.cast_nonneg (α := ℝ) GoodC.card))
      linarith
  -- Sum the error bound over all rows `p : Fin nR`.
  have hTotErr : ∑ sC ∈ GoodC,
      (l0Error A (fun p => (uTrans sC p).ofLp) (fun q => (wStar q).ofLp) : ℝ) ≤
      ((1 + ε₀ / 16 + 1000 * τ / δC + 400 * δ₂ / δC) / (1 - δ₁)) * opt * (GoodC.card : ℝ) := by
    have hRowSum : ∀ sC : VotingSample L_C t₀,
        (l0Error A (fun p => (uTrans sC p).ofLp) (fun q => (wStar q).ofLp) : ℝ) =
          ∑ p : Fin nR,
            ((Finset.univ.filter fun q : Fin nC => ⟪uTrans sC p, wStar q⟫_ℝ ≠ A p q).card : ℝ) := by
      intro sC
      have hnat : l0Error A (fun p => (uTrans sC p).ofLp) (fun q => (wStar q).ofLp) =
          ∑ p : Fin nR,
            (Finset.univ.filter fun q : Fin nC => ⟪uTrans sC p, wStar q⟫_ℝ ≠ A p q).card :=
        l0Error_eq_sum_rows A (uTrans sC) wStar
      exact_mod_cast hnat
    simp_rw [hRowSum]
    rw [Finset.sum_comm]
    calc ∑ p : Fin nR, ∑ sC ∈ GoodC,
            ((Finset.univ.filter fun q : Fin nC => ⟪uTrans sC p, wStar q⟫_ℝ ≠ A p q).card : ℝ)
        ≤ ∑ p : Fin nR, (((1 + ε₀ / 16 + 1000 * τ / δC + 400 * δ₂ / δC) / (1 - δ₁)) *
            (rowOpt p : ℝ) * (GoodC.card : ℝ)) := Finset.sum_le_sum fun p _ => (hRowBounds p).1
      _ = ((1 + ε₀ / 16 + 1000 * τ / δC + 400 * δ₂ / δC) / (1 - δ₁)) *
            (∑ p : Fin nR, (rowOpt p : ℝ)) * (GoodC.card : ℝ) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = _ := by rw [hSumRowOpt]
  -- Filter `GoodC` to `GoodSmall`: every layer `i` with `m i > 0` has `≤ (δR / 2) |L_R.layer i|`
  -- mistaken rows. By Markov + union bound, `|GoodSmall| ≥ (1 - ε₀ / 100) * |GoodC|`.
  let GoodSmall : Finset (VotingSample L_C t₀) := GoodC.filter fun sC =>
    ∀ i : Fin ℓR, 0 < m i →
      (((L_R.layer i).filter fun p => uTrans sC p ≠ uStar p).card : ℝ) ≤
        (δR / 2) * ((L_R.layer i).card : ℝ)
  have hGoodSmallCard : (1 - ε₀ / 100) * (GoodC.card : ℝ) ≤ (GoodSmall.card : ℝ) :=
    phase2_goodSmall_card_ge L_R L_C m hmLe GoodC uTrans rowOpt hSumRowOpt
      (Nat.cast_nonneg _) hδR hδC hδ₁ltHalf hε₁ hMistakeBud hCleanSize
      (fun i hm p hp => by
        have h1 := (hRowBounds p).2
        have hiEq : rowLayer p = i := hRowLayer_eq hp
        simpa only [hiEq] using h1 (hiEq.symm ▸ hm))
  -- Pigeonhole on `GoodSmall` yields `sC* ∈ GoodSmall` with `l0Error ≤ (1 + ε₀ / 8) * opt`.
  obtain ⟨sCStar, hsCStarMem, hMinErr⟩ :=
    phase2_pick_best_sample GoodC GoodSmall (Finset.filter_subset _ _)
      (fun sC => (l0Error A (fun p => (uTrans sC p).ofLp) (fun q => (wStar q).ofLp) : ℝ))
      (fun _ => Nat.cast_nonneg _) (Nat.cast_nonneg _) hGoodPos hGoodSmallCard hTotErr
      hε₀ hε₀le hδ₁ hδ₁le hτ0 hδC hδ₂0 hτbud hδ₂bud
  obtain ⟨hsCG, hsCSmall⟩ := Finset.mem_filter.1 hsCStarMem
  refine ⟨sCStar, voteOf sCStar, uTrans sCStar, (Finset.mem_filter.1 hsCG).2, ?_,
    huTransMem sCStar, huTransProj sCStar, hMinErr, ?_⟩
  · intro i hm p
    simpa only [voteOf, hm, ↓reduceDIte] using hChooseVote p i hm _
  · intro i
    by_cases hm : 0 < m i
    · exact hsCSmall i hm
    · have hemp : ((L_R.layer i).filter fun p => uTrans sCStar p ≠ uStar p) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hp
        have hi : rowLayer p = i := hRowLayer_eq hp
        have huEq : uTrans sCStar p = uStar p := by
          change (if hm' : 0 < m (rowLayer p) then _ else uStar p) = uStar p
          rw [hi, dite_eq_right_iff]
          intro h; exact absurd h hm
        exact not_not.mpr huEq
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (div_nonneg hδR.le (by norm_num)) (Nat.cast_nonneg _)

/-! ### Symmetry of clean hyperblock frontiers and two-sided Phase 2 (`main.tex:1118–1125`) -/

/-- Layer cardinalities in a `LayerSystem` are antitone. -/
theorem LayerSystem.antitone_card {n k ℓ : ℕ} {v : Fin n → EuclideanSpace ℝ (Fin k)} {δ₀ : ℝ}
    (L : LayerSystem v δ₀ ℓ) : Antitone fun j : Fin ℓ => (L.layer j).card := by
  intro i j hij
  have hstep : ∀ (a : ℕ) (ha : a + 1 < ℓ),
      (L.layer ⟨a + 1, ha⟩).card ≤ (L.layer ⟨a, by omega⟩).card := by
    intro a ha
    have h1 := L.decay ⟨a, by omega⟩ ha
    have h2 : ((L.layer ⟨a + 1, ha⟩).card : ℝ) ≤ ((L.layer ⟨a, by omega⟩).card : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) (L.layer ⟨a, by omega⟩).card]
    exact_mod_cast h2
  have hind : ∀ (d : ℕ) (hi : i.val + d < ℓ),
      (L.layer ⟨i.val + d, hi⟩).card ≤ (L.layer i).card := by
    intro d
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
      intro hi
      exact (hstep (i.val + d) hi).trans (ih (by omega))
  have hEq : (⟨i.val + (j.val - i.val), by have : i.val ≤ j.val := hij; omega⟩ : Fin ℓ) = j :=
    Fin.ext (by dsimp only; have : i.val ≤ j.val := hij; omega)
  have h := hind (j.val - i.val) (by have : i.val ≤ j.val := hij; omega)
  rwa [hEq] at h

/-- Swapping rows and columns preserves `classifySuperblock`. -/
theorem classifySuperblock_swap {ℓR ℓC : ℕ} (szR : Fin ℓR → ℕ) (szC : Fin ℓC → ℕ)
    (opt ε₁ δ₂ : ℝ) (i : Fin ℓR) (j : Fin ℓC) :
    classifySuperblock szC szR opt ε₁ δ₂ j i = classifySuperblock szR szC opt ε₁ δ₂ i j := by
  have hcl : classifySuperblock szC szR opt ε₁ δ₂ j i = .clean ↔
      classifySuperblock szR szC opt ε₁ δ₂ i j = .clean := by
    rw [classifySuperblock_eq_clean_iff, classifySuperblock_eq_clean_iff]
    constructor
    · intro h i' hi' j' hj'; rw [mul_comm]; exact h j' hj' i' hi'
    · intro h j' hj' i' hi'; rw [mul_comm]; exact h i' hi' j' hj'
  have hdir : classifySuperblock szC szR opt ε₁ δ₂ j i = .dirty ↔
      classifySuperblock szR szC opt ε₁ δ₂ i j = .dirty := by
    rw [classifySuperblock_eq_dirty_iff, classifySuperblock_eq_dirty_iff]
    constructor
    · intro h i' hi' j' hj'; rw [mul_comm]; exact h j' hj' i' hi'
    · intro h j' hj' i' hi'; rw [mul_comm]; exact h i' hi' j' hj'
  cases h1 : classifySuperblock szC szR opt ε₁ δ₂ j i <;>
  cases h2 : classifySuperblock szR szC opt ε₁ δ₂ i j
  · rfl
  · exact absurd (hcl.1 h1) (by rw [h2]; decide)
  · exact absurd (hcl.1 h1) (by rw [h2]; decide)
  · exact absurd (hcl.2 h2) (by rw [h1]; decide)
  · rfl
  · exact absurd (hdir.2 h2) (by rw [h1]; decide)
  · exact absurd (hcl.2 h2) (by rw [h1]; decide)
  · exact absurd (hdir.1 h1) (by rw [h2]; decide)
  · rfl

/-- Swapping rows and columns preserves `HalfCleanReach`. -/
theorem halfCleanReach_swap {ℓR ℓC : ℕ} {szR : Fin ℓR → ℕ} {szC : Fin ℓC → ℕ}
    {opt ε₁ δ₂ : ℝ} {p q : Fin ℓR × Fin ℓC}
    (h : HalfCleanReach szR szC opt ε₁ δ₂ p q) :
    HalfCleanReach szC szR opt ε₁ δ₂ p.swap q.swap := by
  rw [halfCleanReach_iff] at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    refine Relation.ReflTransGen.tail ih ?_
    rw [halfCleanAdj_iff] at hbc ⊢
    refine ⟨?_, ?_, hbc.2.2.symm⟩
    · rw [classifySuperblock_swap]; exact hbc.1
    · rw [classifySuperblock_swap]; exact hbc.2.1

/-- Swapping rows and columns preserves `IsCleanHyperblockCell`. -/
theorem isCleanHyperblockCell_swap {ℓR ℓC : ℕ} (szR : Fin ℓR → ℕ) (szC : Fin ℓC → ℕ)
    (opt ε₁ δ₂ : ℝ) (i : Fin ℓR) (j : Fin ℓC) :
    IsCleanHyperblockCell szC szR opt ε₁ δ₂ j i ↔
      IsCleanHyperblockCell szR szC opt ε₁ δ₂ i j := by
  have hR : ∀ {j₁ j₂}, SameRowHyper szC szR opt ε₁ δ₂ j₁ j₂ ↔
      SameColHyper szR szC opt ε₁ δ₂ j₁ j₂ := by
    intro j₁ j₂
    rw [sameRowHyper_iff, sameColHyper_iff]
    constructor
    · rintro (h | ⟨i₁, i₂, hr⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i₁, i₂, halfCleanReach_swap hr⟩
    · rintro (h | ⟨i₁, i₂, hr⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i₁, i₂, halfCleanReach_swap hr⟩
  have hC : ∀ {i₁ i₂}, SameColHyper szC szR opt ε₁ δ₂ i₁ i₂ ↔
      SameRowHyper szR szC opt ε₁ δ₂ i₁ i₂ := by
    intro i₁ i₂
    rw [sameColHyper_iff, sameRowHyper_iff]
    constructor
    · rintro (h | ⟨j₁, j₂, hr⟩)
      · exact Or.inl h
      · exact Or.inr ⟨j₁, j₂, halfCleanReach_swap hr⟩
    · rintro (h | ⟨j₁, j₂, hr⟩)
      · exact Or.inl h
      · exact Or.inr ⟨j₁, j₂, halfCleanReach_swap hr⟩
  rw [isCleanHyperblockCell_iff, isCleanHyperblockCell_iff]
  constructor
  · intro h i' j' hi' hj'
    rw [mul_comm]
    exact h j' i' (hR.2 hj') (hC.2 hi')
  · intro h j' i' hj' hi'
    rw [mul_comm]
    exact h i' j' (hC.1 hi') (hR.1 hj')

/-- `mCol` equals `mRow` with rows and columns swapped. -/
theorem mCol_eq_mRow_swap {ℓR ℓC : ℕ} (szR : Fin ℓR → ℕ) (szC : Fin ℓC → ℕ)
    (opt ε₁ δ₂ : ℝ) (j : Fin ℓC) :
    mCol szR szC opt ε₁ δ₂ j = mRow szC szR opt ε₁ δ₂ j := by
  classical
  rw [mCol_eq_sup, mRow_eq_sup]
  congr 2
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, isCleanHyperblockCell_swap]

/-- `mCol` is bounded by `ℓR`. -/
theorem mCol_le {ℓR ℓC : ℕ} (szR : Fin ℓR → ℕ) (szC : Fin ℓC → ℕ)
    (opt ε₁ δ₂ : ℝ) (j : Fin ℓC) :
    mCol szR szC opt ε₁ δ₂ j ≤ ℓR := by
  rw [mCol_eq_mRow_swap]; exact mRow_le szC szR opt ε₁ δ₂ j

/-- Symmetric super-separation after `mCol j` (`main.tex:1112`). -/
theorem supersep_after_mCol {ℓR ℓC : ℕ} {szR : Fin ℓR → ℕ} {szC : Fin ℓC → ℕ}
    {opt ε₁ δ₂ : ℝ} (hδ₂ : 0 ≤ δ₂) (hantiR : Antitone szR) {j : Fin ℓC}
    {m : ℕ} (hm : mCol szR szC opt ε₁ δ₂ j = m) (hmpos : 0 < m) (hmlt : m < ℓR) :
    (szR ⟨m, hmlt⟩ : ℝ) < δ₂ * (szR ⟨m - 1, by omega⟩ : ℝ) := by
  rw [mCol_eq_mRow_swap] at hm
  exact supersep_after_mRow hδ₂ hantiR hm hmpos hmlt

/-- If `mRow i > 0`, then `(i, mRow i - 1)` is a clean hyperblock cell. -/
theorem isCleanHyperblockCell_mRow_pred {ℓR ℓC : ℕ} (szR : Fin ℓR → ℕ) (szC : Fin ℓC → ℕ)
    (opt ε₁ δ₂ : ℝ) (i : Fin ℓR) (hm : 0 < mRow szR szC opt ε₁ δ₂ i) :
    IsCleanHyperblockCell szR szC opt ε₁ δ₂ i
      ⟨mRow szR szC opt ε₁ δ₂ i - 1, by have := mRow_le szR szC opt ε₁ δ₂ i; omega⟩ := by
  classical
  let F := Finset.univ.filter fun j : Fin ℓC => IsCleanHyperblockCell szR szC opt ε₁ δ₂ i j
  have hFne : F.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hm0 : mRow szR szC opt ε₁ δ₂ i = 0 := by
      rw [mRow_eq_sup]; change (F.image fun j => j.val + 1).sup id = 0; simp [hemp]
    omega
  have hmem : mRow szR szC opt ε₁ δ₂ i ∈ F.image (fun j : Fin ℓC => j.val + 1) := by
    rw [mRow_eq_sup]
    change (F.image fun j => j.val + 1).sup id ∈ F.image (fun j : Fin ℓC => j.val + 1)
    have hneIm : (F.image fun j : Fin ℓC => j.val + 1).Nonempty := hFne.image _
    have hsup : (F.image fun j : Fin ℓC => j.val + 1).sup id =
        (F.image fun j : Fin ℓC => j.val + 1).max' hneIm :=
      le_antisymm (Finset.sup_le fun x hx => Finset.le_max' _ x hx)
        (Finset.le_sup (f := id) (Finset.max'_mem _ hneIm))
    rw [hsup]
    exact Finset.max'_mem _ hneIm
  obtain ⟨j, hjF, hjEq⟩ := Finset.mem_image.1 hmem
  have hjeq' : j = ⟨mRow szR szC opt ε₁ δ₂ i - 1, by
      have := mRow_le szR szC opt ε₁ δ₂ i; omega⟩ := Fin.ext (by dsimp only; omega)
  exact hjeq' ▸ (Finset.mem_filter.1 hjF).2

/-- If `mCol j > 0`, then `(mCol j - 1, j)` is a clean hyperblock cell. -/
theorem isCleanHyperblockCell_mCol_pred {ℓR ℓC : ℕ} (szR : Fin ℓR → ℕ) (szC : Fin ℓC → ℕ)
    (opt ε₁ δ₂ : ℝ) (j : Fin ℓC) (hm : 0 < mCol szR szC opt ε₁ δ₂ j) :
    IsCleanHyperblockCell szR szC opt ε₁ δ₂
      ⟨mCol szR szC opt ε₁ δ₂ j - 1, by have := mCol_le szR szC opt ε₁ δ₂ j; omega⟩ j := by
  have hm' : 0 < mRow szC szR opt ε₁ δ₂ j := by rwa [← mCol_eq_mRow_swap]
  have h := isCleanHyperblockCell_mRow_pred szC szR opt ε₁ δ₂ j hm'
  rw [isCleanHyperblockCell_swap] at h
  have hEq : (⟨mRow szC szR opt ε₁ δ₂ j - 1, by
      have := mRow_le szC szR opt ε₁ δ₂ j; omega⟩ : Fin ℓR) =
      ⟨mCol szR szC opt ε₁ δ₂ j - 1, by have := mCol_le szR szC opt ε₁ δ₂ j; omega⟩ := by
    ext; simp [mCol_eq_mRow_swap]
  rwa [hEq] at h

/-- `l0Error` is invariant under matrix transpose swapping `U` and `W`. -/
theorem l0Error_transpose {nR nC k : ℕ} (A : Matrix (Fin nR) (Fin nC) ℝ)
    (U : Matrix (Fin nR) (Fin k) ℝ) (W : Matrix (Fin nC) (Fin k) ℝ) :
    l0Error Aᵀ W U = l0Error A U W := by
  classical
  rw [l0Error_eq_card_filter, l0Error_eq_card_filter]
  refine Finset.card_bij (fun p _ => p.swap) ?_ (fun _ _ _ _ h => Prod.swap_injective h) ?_
  · intro p hp
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have h := (Finset.mem_filter.1 hp).2
    simpa [Matrix.transpose_apply, dotProduct_comm] using h
  · intro q hq
    refine ⟨q.swap, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, Prod.swap_swap q⟩
    have h := (Finset.mem_filter.1 hq).2
    simpa [Matrix.transpose_apply, dotProduct_comm] using h

/-- **Full two-sided Phase 2 (`main.tex:1046–1125`)**: applying Phase 2a row voting on `(A, U*, W*)`
followed by Phase 2b column voting on `(Aᵀ, W*, U₁)` (using `LayerSystem.perturb` for `U₁`) yields
`τ`-good voting samples `(sC, sR)` and voted vectors `(u₁, w₂)` such that:
1. `u₁ p ∈ L_R.subspace i` for `p ∈ L_R.layer i`, and `w₂ q ∈ L_C.subspace j` for `q ∈ L_C.layer j`,
2. `u₁ p` projects to a `sC`-voting minimizer on
   `projectedSubspace (L_R.subspace i) (L_C.subspace (mRow i - 1))`,
3. `w₂ q` projects to a `sR`-voting minimizer (using `u₁`!) on
   `projectedSubspace (L_C.subspace j) (L_R.subspace (mCol j - 1))`, and
4. `l0Error A u₁ w₂ ≤ (1 + P.ε₀ / 3) * l0Error A uStar wStar`. -/
theorem exists_phase2_voted_solution {nR nC k ℓR ℓC : ℕ} {ε : ℝ}
    {P : PTASParams} (hP : P.Valid k ε)
    (A : Matrix (Fin nR) (Fin nC) ℝ)
    (uStar : Fin nR → EuclideanSpace ℝ (Fin k)) (wStar : Fin nC → EuclideanSpace ℝ (Fin k))
    (L_R : LayerDecomposition uStar P.δ₀ ℓR) (L_C : LayerDecomposition wStar P.δ₀ ℓC)
    (hℓR : ℓR ≤ k + 1) (hℓC : ℓC ≤ k + 1)
    [DecidableEq (EuclideanSpace ℝ (Fin k))] :
    let opt : ℝ := (l0Error A (fun p => (uStar p).ofLp) (fun q => (wStar q).ofLp) : ℝ)
    let szR : Fin ℓR → ℕ := fun i => (L_R.layer i).card
    let szC : Fin ℓC → ℕ := fun j => (L_C.layer j).card
    let mR : Fin ℓR → ℕ := mRow szR szC opt P.ε₁ P.δ₂
    let mC : Fin ℓC → ℕ := mCol szR szC opt P.ε₁ P.δ₂
    ∃ (u₁ : Fin nR → EuclideanSpace ℝ (Fin k))
      (w₂ : Fin nC → EuclideanSpace ℝ (Fin k))
      (uVote : Fin nR → Fin ℓR → EuclideanSpace ℝ (Fin k))
      (wVote : Fin nC → Fin ℓC → EuclideanSpace ℝ (Fin k)),
      (∀ i, ∀ p ∈ L_R.layer i, u₁ p ∈ L_R.subspace i) ∧
      (∀ j, ∀ q ∈ L_C.layer j, w₂ q ∈ L_C.subspace j) ∧
      (∀ i (hm : 0 < mR i), ∀ p ∈ L_R.layer i,
        (projectedSubspace (L_R.subspace i) (L_C.subspace ⟨mR i - 1, by
            have : mR i ≤ ℓC := mRow_le szR szC opt P.ε₁ P.δ₂ i; omega⟩)).starProjection (u₁ p) =
          uVote p i) ∧
      (∀ j (hm : 0 < mC j), ∀ q ∈ L_C.layer j,
        (projectedSubspace (L_C.subspace j) (L_R.subspace ⟨mC j - 1, by
            have : mC j ≤ ℓR := mCol_le szR szC opt P.ε₁ P.δ₂ j; omega⟩)).starProjection (w₂ q) =
          wVote q j) ∧
      (l0Error A (fun p => (u₁ p).ofLp) (fun q => (w₂ q).ofLp) : ℝ) ≤
        (1 + P.ε₀ / 3) * opt ∧
      (∃ sC : VotingSample (L_C.toLayerSystem hP.decay) P.t₀,
        AllTauGood (L_C.toLayerSystem hP.decay) P.τ P.t₀ sC ∧
        ∀ i (hm : 0 < mR i) p,
          IsVotingMinimizer
            (((L_C.toLayerSystem hP.decay).take (mR i) (mRow_le _ _ _ _ _ i)).projectOnto
              (L_R.subspace i))
            hm (fun q => A p q) P.t₀
            (restrictProjectedSample (L_C.toLayerSystem hP.decay) (mR i) (mRow_le _ _ _ _ _ i)
              (L_R.subspace i) sC)
            (uVote p i)) ∧
      (∀ i, (((L_R.layer i).filter fun p => u₁ p ≠ uStar p).card : ℝ) ≤
        (P.δ₀ / 2) * ((L_R.layer i).card : ℝ)) := by
  classical
  intro opt szR szC mR mC
  let L_Rs : LayerSystem uStar P.δ₀ ℓR := L_R.toLayerSystem hP.decay
  let L_Cs : LayerSystem wStar P.δ₀ ℓC := L_C.toLayerSystem hP.decay
  have hantiR : Antitone szR := L_Rs.antitone_card
  have hantiC : Antitone szC := L_Cs.antitone_card
  have hδTauPos : 0 < P.δ₁ / (8 * ((k : ℝ) + 1)) := by
    have := hP.δ₁_pos; positivity
  -- Phase 2a: row voting against `L_Cs`.
  have hGoodC : (1 - P.δ₁) * (Fintype.card (VotingSample L_Cs P.t₀) : ℝ) ≤
      ((Finset.univ.filter (AllTauGood L_Cs P.τ P.t₀)).card : ℝ) := by
    have h1 := prob_allTauGood_ge L_Cs hP.τ_pos hP.τ_le10 hδTauPos hP.t₀_tau
    have hℓle : (ℓC : ℝ) * (P.δ₁ / (8 * ((k : ℝ) + 1))) ≤ P.δ₁ := by
      have hle : (ℓC : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hℓC
      have hmul := mul_le_mul_of_nonneg_right hle hδTauPos.le
      have hsimp : ((k : ℝ) + 1) * (P.δ₁ / (8 * ((k : ℝ) + 1))) = P.δ₁ / 8 := by field_simp
      linarith [hP.δ₁_pos]
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (VotingSample L_Cs P.t₀))]
  have hCleanR : ∀ i (hmpos : 0 < mR i),
      opt / P.ε₁ < ((L_R.layer i).card : ℝ) *
        ((L_Cs.layer ⟨mR i - 1,
          by have : mR i ≤ ℓC := mRow_le szR szC opt P.ε₁ P.δ₂ i; omega⟩).card : ℝ) := by
    intro i hmpos
    have hcell := isCleanHyperblockCell_mRow_pred szR szC opt P.ε₁ P.δ₂ i hmpos
    have hcl := (isCleanHyperblockCell_iff.1 hcell) i
      ⟨mR i - 1, by have : mR i ≤ ℓC := mRow_le szR szC opt P.ε₁ P.δ₂ i; omega⟩
      (sameRowHyper_iff.2 (Or.inl (SameSuperlayer.refl i)))
      (sameColHyper_iff.2 (Or.inl (SameSuperlayer.refl _)))
    have hgt := classifyBlock_eq_clean_iff.1 hcl
    simpa [szR, szC, L_Cs, LayerDecomposition.toLayerSystem_layer, Nat.cast_mul] using hgt
  have hMistA : 800 * (ℓR : ℝ) * P.ε₁ / (P.δ₀ * P.δ₀) ≤ P.ε₀ / 100 := by
    have h1 : (ℓR : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hℓR
    have h2 : 800 * (ℓR : ℝ) * P.ε₁ / (P.δ₀ * P.δ₀) ≤
        3200 * ((k : ℝ) + 1) * P.ε₁ / P.δ₀ ^ 2 := by
      rw [sq]
      refine div_le_div_of_nonneg_right ?_ (mul_pos hP.δ₀_pos hP.δ₀_pos).le
      nlinarith [hP.ε₁_pos]
    exact h2.trans hP.mistake_budget
  have hτltA : P.τ < P.δ₀ / 100 := by linarith [hP.τ_lt_half, hP.δ₀_pos]
  have hτbudA : 1000 * P.τ / P.δ₀ ≤ P.ε₀ / 100 := by
    have h1 : 1000 * P.τ / P.δ₀ ≤ 1000 * P.τ / (P.δ₀ / 2) :=
      div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hP.τ_pos.le) (by linarith [hP.δ₀_pos])
        (by linarith [hP.δ₀_pos])
    exact h1.trans hP.τ_budget
  have hδ₂budA : 400 * P.δ₂ / P.δ₀ ≤ P.ε₀ / 100 := by
    have h1 : 400 * P.δ₂ / P.δ₀ ≤ 400 * P.δ₂ / (P.δ₀ / 2) :=
      div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hP.δ₂_pos.le) (by linarith [hP.δ₀_pos])
        (by linarith [hP.δ₀_pos])
    exact h1.trans hP.δ₂_budget
  obtain ⟨sC, uVote, u₁, hsCG, huVoteMin, hu₁Mem, hu₁Proj, hu₁Err, hu₁Diff⟩ :=
    exists_phase2_row_voted A uStar wStar L_R L_Cs L_C.cover mR
      (fun i => mRow_le szR szC opt P.ε₁ P.δ₂ i)
      (fun i hmpos hmlt => supersep_after_mRow hP.δ₂_pos.le hantiC rfl hmpos hmlt)
      hCleanR hP.ε₀_pos hP.ε₀_le hP.δ₀_pos hP.δ₀_pos hP.δ₀_le hP.δ₁_pos hP.δ₁_small
      hP.τ_pos.le hτltA hτbudA hP.ε₁_pos hP.δ₂_pos.le hδ₂budA hMistA
      (fun i hmpos => hP.t₀_vote1 (mR i) hmpos ((mRow_le szR szC opt P.ε₁ P.δ₂ i).trans hℓC))
      hGoodC
  -- Phase 2b: column voting on `Aᵀ` against `L_R_U1 = L_Rs.perturb u₁`.
  let L_R1 : LayerSystem u₁ (P.δ₀ / 2) ℓR :=
    L_Rs.perturb u₁ (by simpa [L_Rs] using hu₁Mem) (by simpa [L_Rs] using hu₁Diff)
  have hGoodR1 : (1 - P.δ₁) * (Fintype.card (VotingSample L_R1 P.t₀) : ℝ) ≤
      ((Finset.univ.filter (AllTauGood L_R1 P.τ P.t₀)).card : ℝ) := by
    have h1 := prob_allTauGood_ge L_R1 hP.τ_pos hP.τ_le10 hδTauPos hP.t₀_tau
    have hℓle : (ℓR : ℝ) * (P.δ₁ / (8 * ((k : ℝ) + 1))) ≤ P.δ₁ := by
      have hle : (ℓR : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hℓR
      have hmul := mul_le_mul_of_nonneg_right hle hδTauPos.le
      have hsimp : ((k : ℝ) + 1) * (P.δ₁ / (8 * ((k : ℝ) + 1))) = P.δ₁ / 8 := by field_simp
      linarith [hP.δ₁_pos]
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (VotingSample L_R1 P.t₀))]
  have hCleanC : ∀ j (hmpos : 0 < mC j),
      (l0Error Aᵀ (fun q => (wStar q).ofLp) (fun p => (u₁ p).ofLp) : ℝ) / (2 * P.ε₁) <
        ((L_C.layer j).card : ℝ) *
        ((L_R1.layer ⟨mC j - 1,
          by have : mC j ≤ ℓR := mCol_le szR szC opt P.ε₁ P.δ₂ j; omega⟩).card : ℝ) := by
    intro j hmpos
    have hcell := isCleanHyperblockCell_mCol_pred szR szC opt P.ε₁ P.δ₂ j hmpos
    have hcl := (isCleanHyperblockCell_iff.1 hcell)
      ⟨mC j - 1, by have : mC j ≤ ℓR := mCol_le szR szC opt P.ε₁ P.δ₂ j; omega⟩ j
      (sameRowHyper_iff.2 (Or.inl (SameSuperlayer.refl _)))
      (sameColHyper_iff.2 (Or.inl (SameSuperlayer.refl j)))
    have hgt : opt / P.ε₁ < ((L_C.layer j).card : ℝ) *
        ((L_R1.layer ⟨mC j - 1,
          by have : mC j ≤ ℓR := mCol_le szR szC opt P.ε₁ P.δ₂ j; omega⟩).card : ℝ) := by
      have h0 := classifyBlock_eq_clean_iff.1 hcl
      dsimp only [L_R1]
      rw [LayerSystem.perturb_layer]
      dsimp only [L_Rs]
      rw [LayerDecomposition.toLayerSystem_layer]
      simpa [szR, szC, Nat.cast_mul, mul_comm] using h0
    have htr : (l0Error Aᵀ (fun q => (wStar q).ofLp) (fun p => (u₁ p).ofLp) : ℝ) =
        (l0Error A (fun p => (u₁ p).ofLp) (fun q => (wStar q).ofLp) : ℝ) := by
      exact_mod_cast l0Error_transpose A (fun p => (u₁ p).ofLp) (fun q => (wStar q).ofLp)
    have hle2 : (l0Error Aᵀ (fun q => (wStar q).ofLp) (fun p => (u₁ p).ofLp) : ℝ) / (2 * P.ε₁) ≤
        opt / P.ε₁ := by
      rw [htr, div_le_iff₀ (mul_pos two_pos hP.ε₁_pos)]
      have hsimp : opt / P.ε₁ * (2 * P.ε₁) = 2 * opt := by
        rw [mul_comm (2 : ℝ) P.ε₁, ← mul_assoc, div_mul_cancel₀ opt hP.ε₁_pos.ne']; ring
      rw [hsimp]
      nlinarith [hP.ε₀_le, Nat.cast_nonneg (α := ℝ)
        (l0Error A (fun p => (uStar p).ofLp) (fun q => (wStar q).ofLp))]
    exact lt_of_le_of_lt hle2 hgt
  have hMistB : 800 * (ℓC : ℝ) * (2 * P.ε₁) / (P.δ₀ * (P.δ₀ / 2)) ≤ P.ε₀ / 100 := by
    have h1 : (ℓC : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hℓC
    have h2 : 800 * (ℓC : ℝ) * (2 * P.ε₁) / (P.δ₀ * (P.δ₀ / 2)) =
        3200 * (ℓC : ℝ) * P.ε₁ / P.δ₀ ^ 2 := by
      field_simp; ring
    rw [h2]
    have h3 : 3200 * (ℓC : ℝ) * P.ε₁ / P.δ₀ ^ 2 ≤ 3200 * ((k : ℝ) + 1) * P.ε₁ / P.δ₀ ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg P.δ₀)
      nlinarith [hP.ε₁_pos]
    exact h3.trans hP.mistake_budget
  obtain ⟨_sR, wVote, w₂, _hsRG, _hwVoteMin, hw₂Mem, hw₂Proj, hw₂Err, _hw₂Diff⟩ :=
    exists_phase2_row_voted Aᵀ wStar u₁ L_C L_R1 L_R.cover mC
      (fun j => mCol_le szR szC opt P.ε₁ P.δ₂ j)
      (fun j hmpos hmlt => supersep_after_mCol hP.δ₂_pos.le hantiR rfl hmpos hmlt)
      hCleanC hP.ε₀_pos hP.ε₀_le hP.δ₀_pos (by linarith [hP.δ₀_pos]) (by linarith [hP.δ₀_le])
      hP.δ₁_pos hP.δ₁_small hP.τ_pos.le hP.τ_lt_half hP.τ_budget
      (mul_pos two_pos hP.ε₁_pos) hP.δ₂_pos.le hP.δ₂_budget hMistB
      (fun j hmpos => hP.t₀_vote2 (mC j) hmpos ((mCol_le szR szC opt P.ε₁ P.δ₂ j).trans hℓR))
      hGoodR1
  have hFinalErr : (l0Error A (fun p => (u₁ p).ofLp) (fun q => (w₂ q).ofLp) : ℝ) ≤
      (1 + P.ε₀ / 3) * opt := by
    have htr1 : (l0Error A (fun p => (u₁ p).ofLp) (fun q => (w₂ q).ofLp) : ℝ) =
        (l0Error Aᵀ (fun q => (w₂ q).ofLp) (fun p => (u₁ p).ofLp) : ℝ) := by
      exact_mod_cast (l0Error_transpose A (fun p => (u₁ p).ofLp) (fun q => (w₂ q).ofLp)).symm
    have htr2 : (l0Error Aᵀ (fun q => (wStar q).ofLp) (fun p => (u₁ p).ofLp) : ℝ) =
        (l0Error A (fun p => (u₁ p).ofLp) (fun q => (wStar q).ofLp) : ℝ) := by
      exact_mod_cast l0Error_transpose A (fun p => (u₁ p).ofLp) (fun q => (wStar q).ofLp)
    rw [htr1]
    have h1 : (l0Error Aᵀ (fun q => (w₂ q).ofLp) (fun p => (u₁ p).ofLp) : ℝ) ≤
        (1 + P.ε₀ / 8) * ((1 + P.ε₀ / 8) * opt) := by
      rw [htr2] at hw₂Err
      exact hw₂Err.trans (mul_le_mul_of_nonneg_left hu₁Err (by linarith [hP.ε₀_pos]))
    have hsq : (1 + P.ε₀ / 8) * (1 + P.ε₀ / 8) ≤ 1 + P.ε₀ / 3 := by
      nlinarith [hP.ε₀_pos, hP.ε₀_le]
    have hoptNN : 0 ≤ opt := Nat.cast_nonneg _
    nlinarith
  exact ⟨u₁, w₂, uVote, wVote, hu₁Mem, hw₂Mem, hu₁Proj, hw₂Proj, hFinalErr,
    ⟨sC, hsCG, huVoteMin⟩, fun i => (le_of_eq (congrArg (fun m : ℕ => (m : ℝ))
      (congrArg Finset.card (Finset.filter_congr_decidable _ _ _)))).trans (hu₁Diff i)⟩

end Papers.arxiv_2311_00892
