module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David E. Roberson, Tim Seppelt, "Lasserre
   Hierarchy for Graph Isomorphism and Homomorphism Indistinguishability", arXiv:2302.10538,
   https://arxiv.org/abs/2302.10538, DOI: https://doi.org/10.46298/theoretics.24.20. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finsupp.Defs
public import Papers.arxiv_2302_10538.Bilabelled
public import Papers.arxiv_2302_10538.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# Lasserre Systems, Multiset Formulations, and $\mathcal{K}$-Isomorphism Equivalences

Formalizes Appendix A (Lemma A.1 / `app:lasserre`), Section 3.2 (Remark 3.7 / `rem:num-vertices`),
and Section 3.3 (Theorems 3.8, 3.9 / `sec:connection-lasserre`) of `final-theoretics.tex`
(`arXiv:2302.10538v3`):
* Multiset-indexed Lasserre system `SharpMultisetLasserreSol` with sharp index bound `t - 1` in
  `(ao6)`–`(ao7)`, and equivalence with `LasserreEquiv`
  (`sharpMultisetLasserreEquiv_iff_lasserreEquiv`).
* Counterexample (`not_literal_ao6_counterexample`) showing the literal index bound `2 * t - 2`
  printed in `(ao6)` fails at `t = 2` on $K_2$ (source erratum in Appendix A).
* Equal-cardinality consequences (`KIsomorphismMatrix.card_eq_card`, `KIsomorphic.card_eq_card`)
  and equivalence between complex and real $\mathcal{S}_+$-isomorphism
  (`kIsomorphic_sPlus_iff_realSPlus`).
* Main Section 3.3 characterizations: `lasserreEquiv_iff_kIsomorphic_sPlus` (Theorem 3.8),
  `lasserreEquiv_iff_kIsomorphic_realSPlus`, and `lasserrePlusEquiv_iff_kIsomorphic_dnn`
  (Theorem 3.9).
-/

public section

namespace Papers.arxiv_2302_10538

open SimpleGraph
open scoped ComplexOrder Matrix InnerProductSpace

section LinearAlgebraHelpers

private lemma exists_gram_vectors {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    ∃ v : ι → EuclideanSpace ℝ ι, ∀ i j : ι, ⟪v i, v j⟫_ℝ = A i j := by
  classical
  have hH := hA.isHermitian; let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
  refine ⟨fun i ↦ WithLp.toLp 2 (fun k ↦ U i k * Real.sqrt (hH.eigenvalues k)), fun i j ↦ ?_⟩
  have hAij := congrFun (congrFun hH.spectral_theorem i) j
  simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    RCLike.ofReal_real_eq_id, Function.comp_def, id_eq, mul_ite, mul_zero] at hAij
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
  calc ∑ k : ι, (U j k * Real.sqrt (hH.eigenvalues k)) * (U i k * Real.sqrt (hH.eigenvalues k))
      = ∑ k : ι, U i k * (Real.sqrt (hH.eigenvalues k) * Real.sqrt (hH.eigenvalues k)) * U j k :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ x : ι, (∑ k : ι, if k = x then U i k * hH.eigenvalues k else 0) * star U x j :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [Finset.sum_ite_eq', Matrix.star_apply, Real.mul_self_sqrt (hA.eigenvalues_nonneg x)]
            simp
    _ = A i j := hAij.symm

private lemma posSemidef_gram_direct {n E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : n → E) : (Matrix.gram ℝ v).PosSemidef := by
  refine ⟨Matrix.isHermitian_gram ℝ v, fun x ↦ ?_⟩
  have h : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (Matrix.gram ℝ v i j) * xj) =
      ⟪x.sum fun i xi ↦ xi • v i, x.sum fun i xi ↦ xi • v i⟫_ℝ := by
    simp only [Finsupp.sum, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      Matrix.gram_apply, star_trivial, conj_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [real_inner_comm (v i) (v j)]; ring
  rw [h]; exact real_inner_self_nonneg

private lemma posSemidef_ofReal_map {ι : Type*} [Finite ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) : (A.map Complex.ofReal).PosSemidef := by
  let _ : Fintype ι := Fintype.ofFinite ι; obtain ⟨v, hv⟩ := exists_gram_vectors hA
  let w : ι → EuclideanSpace ℂ ι := fun i ↦ WithLp.toLp 2 (fun k ↦ (v i k : ℂ))
  have hgram : A.map Complex.ofReal = Matrix.gram ℂ w := by
    ext i j; simp only [Matrix.map_apply, Matrix.gram_apply, PiLp.inner_apply, RCLike.inner_apply]
    rw [← hv i j, PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial,
      Complex.ofReal_sum, Complex.ofReal_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [w, mul_comm]
  rw [hgram]; exact Matrix.posSemidef_gram ℂ w

private lemma posSemidef_re_of_isRealSPlus {ι : Type*} [Finite ι] {M : Matrix ι ι ℂ}
    (hM : IsRealSPlus M) : (Matrix.of fun i j ↦ (M i j).re).PosSemidef := by
  let _ : Fintype ι := Fintype.ofFinite ι; let MR : Matrix ι ι ℝ := Matrix.of fun i j ↦ (M i j).re
  have hMR_eq : ∀ i j, M i j = (MR i j : ℂ) := fun i j ↦ Complex.ext rfl (by simpa using hM.2 i j)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by
    ext i j; simp only [Matrix.conjTranspose_apply, star_trivial]
    apply Complex.ofReal_inj.mp; rw [← hMR_eq i j, ← hMR_eq j i]
    simpa [Matrix.conjTranspose_apply, hMR_eq j i] using
      congrFun (congrFun hM.1.isHermitian i) j) fun x ↦ ?_
  have hpos := hM.1.dotProduct_mulVec_nonneg (Complex.ofReal ∘ x)
  have hre : ((star x ⬝ᵥ (MR *ᵥ x) : ℝ) : ℂ) =
      star (Complex.ofReal ∘ x) ⬝ᵥ (M *ᵥ (Complex.ofReal ∘ x)) := by
    simp only [dotProduct, Matrix.mulVec, Complex.ofReal_sum, Complex.ofReal_mul, Pi.star_apply,
      star_trivial, Function.comp_apply, Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hMR_eq i j]
  rw [← hre] at hpos; exact (Complex.nonneg_iff.mp hpos).1

private def insertFunEquiv {α β : Type*} [DecidableEq α] (a : α) {S : Finset α} (ha : a ∉ S) :
    (↥(insert a S) → β) ≃ β × (↥S → β) where
  toFun f := (f ⟨a, Finset.mem_insert_self a S⟩, fun p ↦ f ⟨p.1, Finset.mem_insert_of_mem p.2⟩)
  invFun wf p := if hp : p.1 = a then wf.1 else wf.2 ⟨p.1, Finset.mem_of_mem_insert_of_ne p.2 hp⟩
  left_inv f := funext fun ⟨p, hp⟩ ↦ by by_cases hpa : p = a <;> simp [hpa]
  right_inv wf := Prod.ext (by simp) (funext fun p ↦ by
    have hp : p.1 ≠ a := fun heq ↦ ha (heq ▸ p.2); simp [hp])

private lemma sum_vec_eq_of_orth_inner {α E : Type*} [Fintype α] [DecidableEq α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : α → E) (v₀ : E) (f : α → ℝ)
    (hdiag : ∀ x x' : α, ⟪v x, v x'⟫_ℝ = if x = x' then f x else 0)
    (hcross : ∀ x : α, ⟪v₀, v x⟫_ℝ = f x) (hsum : ∑ x : α, f x = ⟪v₀, v₀⟫_ℝ) :
    (∑ x : α, v x) = v₀ := by
  let S := ∑ x : α, v x
  have hSS : ⟪S, S⟫_ℝ = ⟪v₀, v₀⟫_ℝ := by
    dsimp only [S]; rw [sum_inner]; simp_rw [inner_sum, hdiag]; simp [hsum]
  have hvS : ⟪v₀, S⟫_ℝ = ⟪v₀, v₀⟫_ℝ := by simp only [S, inner_sum, hcross, hsum]
  have hSv : ⟪S, v₀⟫_ℝ = ⟪v₀, v₀⟫_ℝ := by rw [real_inner_comm]; exact hvS
  have hnorm : ⟪v₀ - S, v₀ - S⟫_ℝ = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hSS, hvS, hSv]; ring
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp hnorm)).symm

private lemma card_union_image_le {t : ℕ} {V W : Type*} [DecidableEq V] [DecidableEq W]
    (I : Finset (V × W)) (S : Finset (Fin t)) (g : ↥S → V × W) (hIS : I.card + S.card ≤ t) :
    (I ∪ Finset.univ.image g).card ≤ t := by
  have hcard : (Finset.univ.image g).card ≤ S.card := Finset.card_image_le.trans (by simp)
  exact (Finset.card_union_le _ _).trans (by omega)

private lemma sum_all_pair_vec {t : ℕ} (ht : 1 ≤ t) {V W α E : Type*}
    [DecidableEq V] [DecidableEq W] [Fintype α] [AddCommMonoid E]
    (v : {I : Finset (V × W) // I.card ≤ t} → E) (pair : Fin t → α → V × W)
    (hstep : ∀ (I : Finset (V × W)) (hI : I.card ≤ t - 1) (k : Fin t),
      (∑ x : α, v ⟨insert (pair k x) I, (Finset.card_insert_le _ _).trans (by omega)⟩) =
        v ⟨I, le_trans hI (Nat.sub_le t 1)⟩) :
    (∑ f : Fin t → α, v ⟨Finset.univ.image (fun i ↦ pair i (f i)),
      Finset.card_image_le.trans (by simp)⟩) = v ⟨∅, Nat.zero_le t⟩ := by
  have hgen : ∀ (S : Finset (Fin t)) (I : Finset (V × W)) (hIS : I.card + S.card ≤ t),
      (∑ f : ↥S → α, v ⟨I ∪ Finset.univ.image (fun p : ↥S ↦ pair p.1 (f p)),
        card_union_image_le I S _ hIS⟩) = v ⟨I, le_trans (Nat.le_add_right _ _) hIS⟩ := by
    intro S; induction S using Finset.induction_on with
    | empty =>
      intro I _; have : Unique (↥(∅ : Finset (Fin t)) → α) :=
        ⟨⟨fun p ↦ False.elim (Finset.notMem_empty _ p.2)⟩,
          fun _ ↦ funext fun p ↦ False.elim (Finset.notMem_empty _ p.2)⟩
      rw [Fintype.sum_unique]; congr 1; ext x; simp
    | @insert a S ha ih =>
      intro I hIS
      have hIS' : I.card + (S.card + 1) ≤ t := by rwa [Finset.card_insert_of_notMem ha] at hIS
      rw [Fintype.sum_equiv (insertFunEquiv a ha) _ (fun wf ↦ v ⟨I ∪ Finset.univ.image
          (fun p : ↥(insert a S) ↦ pair p.1 ((insertFunEquiv a ha).symm wf p)),
          card_union_image_le I (insert a S) _ hIS⟩)
          (fun _ ↦ by simp only [Equiv.symm_apply_apply]),
        Fintype.sum_prod_type, Finset.sum_comm, ← ih I (by omega)]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      let J := I ∪ Finset.univ.image (fun p : ↥S ↦ pair p.1 (f p))
      have himg : (Finset.univ.image (fun p : ↥S ↦ pair p.1 (f p))).card ≤ S.card :=
        Finset.card_image_le.trans (by simp)
      have hJ : J.card ≤ t - 1 := (Finset.card_union_le _ _).trans (by omega)
      have hterm : ∀ x : α, I ∪ Finset.univ.image (fun p : ↥(insert a S) ↦
          pair p.1 ((insertFunEquiv a ha).symm (x, f) p)) = insert (pair a x) J := fun x ↦ by
        ext q; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_insert, J, insertFunEquiv, Equiv.coe_fn_symm_mk]; constructor
        · rintro (hq | ⟨⟨p, hp⟩, rfl⟩)
          · exact .inr (.inl hq)
          · by_cases hpa : p = a
            · exact .inl (by simp [hpa])
            · exact .inr (.inr ⟨⟨p, Finset.mem_of_mem_insert_of_ne hp hpa⟩, by simp [hpa]⟩)
        · rintro (rfl | hq | ⟨⟨p, hp⟩, rfl⟩)
          · exact .inr ⟨⟨a, Finset.mem_insert_self a S⟩, by simp⟩
          · exact .inl hq
          · exact .inr ⟨⟨p, Finset.mem_insert_of_mem hp⟩,
              by simp [show p ≠ a from fun h ↦ ha (h ▸ hp)]⟩
      exact (Finset.sum_congr rfl fun x _ ↦ by congr 1; exact Subtype.ext (hterm x)).trans
        (hstep J hJ a)
  let eU : (Fin t → α) ≃ (↥(Finset.univ : Finset (Fin t)) → α) :=
    ⟨fun f p ↦ f p.1, fun f i ↦ f ⟨i, Finset.mem_univ i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine (Fintype.sum_equiv eU _ (fun f ↦
    v ⟨∅ ∪ Finset.univ.image (fun p : ↥(Finset.univ : Finset (Fin t)) ↦ pair p.1 (f p)),
      card_union_image_le ∅ Finset.univ _ (by simp)⟩)
    fun f ↦ by congr 1; ext x; simp [eU]).trans (hgen Finset.univ ∅ (by simp))

end LinearAlgebraHelpers

section AppendixALasserre

/-- Total size $|\alpha| = \sum_p \alpha_p$ of a multiset `α : αType →₀ ℕ`. -/
@[expose] def multisetCard {αType : Type*} (s : αType →₀ ℕ) : ℕ := s.sum fun _ c ↦ c

lemma multisetCard_def {αType : Type*} (s : αType →₀ ℕ) : multisetCard s = s.sum fun _ c ↦ c := rfl

@[simp] lemma multisetCard_zero {αType : Type*} : multisetCard (0 : αType →₀ ℕ) = 0 :=
  Finsupp.sum_zero_index

@[simp] lemma multisetCard_single {αType : Type*} (p : αType) (c : ℕ) :
    multisetCard (Finsupp.single p c) = c := by simp [multisetCard]

@[simp] lemma multisetCard_add {αType : Type*} (s t : αType →₀ ℕ) :
    multisetCard (s + t) = multisetCard s + multisetCard t := by
  classical exact Finsupp.sum_add_index (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)

@[simp] lemma multisetCard_smul {αType : Type*} (c : ℕ) (s : αType →₀ ℕ) :
    multisetCard (c • s) = c * multisetCard s := by
  classical
  simp only [multisetCard, Finsupp.sum]; rw [Finset.mul_sum]
  refine (Finset.sum_subset Finsupp.support_smul fun x _ hx ↦ ?_).trans
    (Finset.sum_congr rfl fun x _ ↦ by simp [smul_eq_mul])
  simp only [Finsupp.mem_support_iff, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, not_not] at hx
  simp [hx]

lemma card_support_le_multisetCard {αType : Type*} (s : αType →₀ ℕ) :
    s.support.card ≤ multisetCard s := by
  rw [multisetCard, Finsupp.sum, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun x hx ↦ Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)

/-- Indicator multiset $\delta_I \in \mathbb{N}^{V \times W}$ of a finite set `I`. -/
@[expose] noncomputable def indicatorMultiset {αType : Type*} (I : Finset αType) : αType →₀ ℕ :=
  ∑ p ∈ I, Finsupp.single p 1

lemma indicatorMultiset_def {αType : Type*} (I : Finset αType) :
    indicatorMultiset I = ∑ p ∈ I, Finsupp.single p 1 := rfl

@[simp] lemma indicatorMultiset_empty {αType : Type*} :
    indicatorMultiset (∅ : Finset αType) = 0 := Finset.sum_empty

@[simp] lemma indicatorMultiset_apply {αType : Type*} [DecidableEq αType]
    (I : Finset αType) (p : αType) : indicatorMultiset I p = if p ∈ I then 1 else 0 := by
  simp [indicatorMultiset, Finset.sum_apply', Finsupp.single_apply]

@[simp] lemma support_indicatorMultiset {αType : Type*} (I : Finset αType) :
    (indicatorMultiset I).support = I := by classical ext p; simp

@[simp] lemma multisetCard_indicatorMultiset {αType : Type*} (I : Finset αType) :
    multisetCard (indicatorMultiset I) = I.card := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    rw [indicatorMultiset_def, Finset.sum_insert ha, ← indicatorMultiset_def,
      multisetCard_add, multisetCard_single, ih, Finset.card_insert_of_notMem ha]; omega

private lemma support_add_nat {αType : Type*} [DecidableEq αType] (s t : αType →₀ ℕ) :
    (s + t).support = s.support ∪ t.support := by
  ext x; simp only [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply]; omega

private lemma support_smul_pos_nat {αType : Type*} {c : ℕ} (hc : 0 < c) (s : αType →₀ ℕ) :
    (c • s).support = s.support := by ext x; simp [Finsupp.mem_support_iff, hc.ne']

/-- A multiset $\alpha \in \mathbb{N}^{V \times W}$ is a partial isomorphism if its support
is a partial isomorphism between `G` and `H`. -/
@[expose] def IsPartialIsoMultiset {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (α : V × W →₀ ℕ) : Prop := IsPartialIso G H α.support

lemma isPartialIsoMultiset_def {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (α : V × W →₀ ℕ) : IsPartialIsoMultiset G H α = IsPartialIso G H α.support := rfl

@[simp, grind =] lemma isPartialIsoMultiset_iff {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {α : V × W →₀ ℕ} :
    IsPartialIsoMultiset G H α ↔ IsPartialIso G H α.support := Iff.rfl

/-- Solution to the multiset-indexed level-`t` Lasserre relaxation of $\mathrm{ISO}(G, H)$
from Appendix A (`app:lasserre`), with sharp shift index bound `t - 1` in `(ao6)` and `(ao7)`. -/
structure SharpMultisetLasserreSol (t : ℕ) {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W) where
  /-- Multiset assignment $z_\alpha$. -/
  val : (V × W →₀ ℕ) → ℝ
  /-- Moment matrix PSD constraint `(ao1)`. -/
  psd : (Matrix.of fun α β : {α : V × W →₀ ℕ // multisetCard α ≤ t} ↦ val (α.1 + β.1)).PosSemidef
  /-- Marginal sum over `V` `(ao2)`. -/
  colSum : ∀ α : V × W →₀ ℕ, multisetCard α ≤ 2 * t - 2 → ∀ h : W,
    ∑ g : V, val (α + Finsupp.single (g, h) 1) = val α
  /-- Marginal sum over `W` `(ao3)`. -/
  rowSum : ∀ α : V × W →₀ ℕ, multisetCard α ≤ 2 * t - 2 → ∀ g : V,
    ∑ h : W, val (α + Finsupp.single (g, h) 1) = val α
  /-- Vanishing off partial isomorphisms `(ao4)`. -/
  partialIso : ∀ α : V × W →₀ ℕ, multisetCard α ≤ 2 * t → ¬ IsPartialIsoMultiset G H α → val α = 0
  /-- Idempotence reduction `(ao5)`. -/
  idem : ∀ α : V × W →₀ ℕ, multisetCard α ≤ 2 * t - 2 → ∀ p : V × W,
    val (α + 2 • Finsupp.single p 1) = val (α + Finsupp.single p 1)
  /-- Shifted localizing PSD constraint `(ao6)` (sharp index bound `t - 1`). -/
  shiftPsd : ∀ p : V × W, (Matrix.of fun α β : {α : V × W →₀ ℕ // multisetCard α ≤ t - 1} ↦
    val (α.1 + β.1 + Finsupp.single p 1)).PosSemidef
  /-- Complement shifted localizing PSD constraint `(ao7)` (sharp index bound `t - 1`). -/
  shiftSubPsd : ∀ p : V × W, (Matrix.of fun α β : {α : V × W →₀ ℕ // multisetCard α ≤ t - 1} ↦
    val (α.1 + β.1) - val (α.1 + β.1 + Finsupp.single p 1)).PosSemidef
  /-- Normalization at the empty multiset `(ao8)`. -/
  zero_eq_one : val 0 = 1

/-- Feasibility of the multiset-indexed level-`t` Lasserre relaxation. -/
@[expose] def SharpMultisetLasserreEquiv (t : ℕ) {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  let _ : Fintype V := Fintype.ofFinite V; let _ : Fintype W := Fintype.ofFinite W
  let _ : DecidableEq V := Classical.decEq V; let _ : DecidableEq W := Classical.decEq W
  Nonempty (SharpMultisetLasserreSol t G H)

lemma sharpMultisetLasserreEquiv_def (t : ℕ) {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) : SharpMultisetLasserreEquiv t G H =
      (let _ : Fintype V := Fintype.ofFinite V; let _ : Fintype W := Fintype.ofFinite W
       let _ : DecidableEq V := Classical.decEq V; let _ : DecidableEq W := Classical.decEq W
       Nonempty (SharpMultisetLasserreSol t G H)) := rfl

private lemma SharpMultisetLasserreSol.val_eq_indicator {t : ℕ} {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (z : SharpMultisetLasserreSol t G H)
    {n : ℕ} (hn : n ≤ 2 * t) :
    ∀ α : V × W →₀ ℕ, multisetCard α = n → (∀ p, α p ≤ 2) →
      z.val α = z.val (indicatorMultiset α.support) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α hcard hle; by_cases htwo : ∃ p, α p = 2
    · obtain ⟨p, hp⟩ := htwo
      let α' : V × W →₀ ℕ := α - 2 • Finsupp.single p 1
      have hα_eq : α = α' + 2 • Finsupp.single p 1 := by
        ext q; by_cases hq : q = p <;> simp [α', hq, hp]
      have hcard' : multisetCard α' + 2 = n := by
        have := congrArg multisetCard hα_eq; simpa [hcard] using this.symm
      let α'' : V × W →₀ ℕ := α' + Finsupp.single p 1
      have hle'' : ∀ q, α'' q ≤ 2 := fun q ↦ by
        by_cases hq : q = p
        · subst hq; simp [α'', α']; omega
        · have h1 := hle q; simp [α'', α', hq]; omega
      have hsup'' : α''.support = α.support := by
        ext q; by_cases hq : q = p <;> simp [α'', α', Finsupp.mem_support_iff, hq, hp]
      have hidem := z.idem α' (by omega) p; rw [← hα_eq] at hidem
      rw [hidem, ih (n - 1) (by omega) (by omega) α'' (by simp [α'']; omega) hle'', hsup'']
    · exact congrArg z.val (Finsupp.ext fun p ↦ by
        rw [indicatorMultiset_apply]; by_cases hp : p ∈ α.support
        · have := Finsupp.mem_support_iff.mp hp; have : α p ≠ 2 := fun h ↦ htwo ⟨p, h⟩
          have := hle p; simp [hp]; omega
        · simp [hp, Finsupp.notMem_support_iff.mp hp])

/-- Equivalence between the multiset formulation of Appendix A (`app:lasserre`) and the subset
formulation `LasserreEquiv`. -/
theorem sharpMultisetLasserreEquiv_iff_lasserreEquiv {t : ℕ} (ht : 1 ≤ t) {V W : Type*}
    [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    SharpMultisetLasserreEquiv t G H ↔ LasserreEquiv t G H := by
  classical
  let _ : Fintype V := Fintype.ofFinite V; let _ : Fintype W := Fintype.ofFinite W
  let _ : DecidableEq V := Classical.decEq V; let _ : DecidableEq W := Classical.decEq W
  constructor
  · rintro ⟨z⟩
    have hfin : Finite {α : V × W →₀ ℕ // multisetCard α ≤ t} :=
      Finite.of_injective (fun (s : {α : V × W →₀ ℕ // multisetCard α ≤ t}) x ↦
        (⟨s.1 x, Nat.lt_succ_of_le (le_trans (by
          by_cases hx : x ∈ s.1.support
          · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hx
          · rw [Finsupp.notMem_support_iff.mp hx]; exact Nat.zero_le _) s.2)⟩ : Fin (t + 1)))
        fun a b hab ↦ Subtype.ext (Finsupp.ext fun x ↦ congrArg Fin.val (congrFun hab x))
    let _ : Fintype {α : V × W →₀ ℕ // multisetCard α ≤ t} := Fintype.ofFinite _
    obtain ⟨v, hv⟩ := exists_gram_vectors z.psd
    have hv_eq : ∀ {α β : V × W →₀ ℕ} (hα : multisetCard α ≤ t) (hβ : multisetCard β ≤ t),
        z.val (α + β) = ⟪v ⟨α, hα⟩, v ⟨β, hβ⟩⟫_ℝ := fun hα hβ ↦ (hv ⟨_, hα⟩ ⟨_, hβ⟩).symm
    have hsum_eq : ∀ I J : Finset (V × W), I.card ≤ t → J.card ≤ t →
        z.val (indicatorMultiset (I ∪ J)) = z.val (indicatorMultiset I + indicatorMultiset J) :=
      fun I J hI hJ ↦ by
        have hsup : (indicatorMultiset I + indicatorMultiset J).support = I ∪ J := by
          rw [support_add_nat, support_indicatorMultiset, support_indicatorMultiset]
        have hcard : multisetCard (indicatorMultiset I + indicatorMultiset J) ≤ 2 * t := by
          simp only [multisetCard_add, multisetCard_indicatorMultiset]; omega
        exact (congrArg z.val (congrArg indicatorMultiset hsup.symm)).trans
          (z.val_eq_indicator hcard _ rfl fun p ↦ by
            simp [indicatorMultiset_apply]; split_ifs <;> omega).symm
    have hins_eq : ∀ (I : Finset (V × W)) (p : V × W), I.card ≤ 2 * t - 2 →
        z.val (indicatorMultiset (insert p I)) =
          z.val (indicatorMultiset I + Finsupp.single p (1 : ℕ)) := fun I p hI ↦ by
        have hsup : (indicatorMultiset I + Finsupp.single p (1 : ℕ)).support = insert p I := by
          rw [support_add_nat, support_indicatorMultiset, Finsupp.support_single _ one_ne_zero,
            Finset.union_singleton]
        have hcard : multisetCard (indicatorMultiset I + Finsupp.single p (1 : ℕ)) ≤ 2 * t := by
          simp only [multisetCard_add, multisetCard_indicatorMultiset, multisetCard_single]; omega
        exact (congrArg z.val (congrArg indicatorMultiset hsup.symm)).trans
          (z.val_eq_indicator hcard _ rfl fun q ↦ by
            simp [indicatorMultiset_apply, Finsupp.single_apply]; split_ifs <;> omega).symm
    refine ⟨{ val := fun I ↦ z.val (indicatorMultiset I)
              psd := by
                let w : {I : Finset (V × W) // I.card ≤ t} → _ :=
                  fun I ↦ v ⟨indicatorMultiset I.1, by simp [I.2]⟩
                have hmat : (Matrix.of fun I J : {I : Finset (V × W) // I.card ≤ t} ↦
                    z.val (indicatorMultiset (I.1 ∪ J.1))) = Matrix.gram ℝ w := by
                  ext I J
                  simp only [Matrix.of_apply, Matrix.gram_apply, w, hsum_eq I.1 J.1 I.2 J.2]
                  exact hv_eq _ _
                rw [hmat]; exact posSemidef_gram_direct w
              rowSum := fun I hI g ↦ (Finset.sum_congr rfl fun h _ ↦ hins_eq I (g, h) hI).trans
                (z.rowSum (indicatorMultiset I) (by simpa using hI) g)
              colSum := fun I hI h ↦ (Finset.sum_congr rfl fun g _ ↦ hins_eq I (g, h) hI).trans
                (z.colSum (indicatorMultiset I) (by simpa using hI) h)
              partialIso := fun I hI hnot ↦
                z.partialIso (indicatorMultiset I) (by simpa using hI) (by simpa using hnot)
              empty_eq_one := by simp [z.zero_eq_one] }⟩
  · rintro ⟨y⟩
    obtain ⟨v, hv⟩ := exists_gram_vectors y.psd
    have hv_eq : ∀ {I J : Finset (V × W)} (hI : I.card ≤ t) (hJ : J.card ≤ t),
        y.val (I ∪ J) = ⟪v ⟨I, hI⟩, v ⟨J, hJ⟩⟫_ℝ := fun hI hJ ↦ (hv ⟨_, hI⟩ ⟨_, hJ⟩).symm
    have hins_sup : ∀ (α : V × W →₀ ℕ) (p : V × W),
        (α + Finsupp.single p 1).support = insert p α.support := fun α p ↦ by
      rw [support_add_nat, Finsupp.support_single _ one_ne_zero, Finset.union_singleton]
    have hsup_p : ∀ (a b : V × W →₀ ℕ) (p : V × W), (a + b + Finsupp.single p 1).support =
        (a + Finsupp.single p 1).support ∪ (b + Finsupp.single p 1).support := fun a b p ↦ by
      simp only [hins_sup, support_add_nat]; ext x; simp
    have hcard_p : ∀ (α : {α : V × W →₀ ℕ // multisetCard α ≤ t - 1}) (p : V × W),
        (α.1 + Finsupp.single p 1).support.card ≤ t := fun α p ↦ by
      have h1 := card_support_le_multisetCard α.1; have h2 := α.2
      rw [hins_sup]; exact (Finset.card_insert_le _ _).trans (by omega)
    refine ⟨{ val := fun α ↦ y.val α.support
              psd := by
                let w : {α : V × W →₀ ℕ // multisetCard α ≤ t} → _ :=
                  fun α ↦ v ⟨α.1.support, (card_support_le_multisetCard α.1).trans α.2⟩
                have hmat : (Matrix.of fun α β : {α : V × W →₀ ℕ // multisetCard α ≤ t} ↦
                    y.val (α.1 + β.1).support) = Matrix.gram ℝ w := by
                  ext α β; simp only [Matrix.of_apply, Matrix.gram_apply, w, support_add_nat]
                  exact hv_eq _ _
                rw [hmat]; exact posSemidef_gram_direct w
              colSum := fun α hα h ↦ by
                rw [← y.colSum α.support ((card_support_le_multisetCard α).trans hα) h]
                exact Finset.sum_congr rfl fun g _ ↦ by rw [hins_sup]
              rowSum := fun α hα g ↦ by
                rw [← y.rowSum α.support ((card_support_le_multisetCard α).trans hα) g]
                exact Finset.sum_congr rfl fun h _ ↦ by rw [hins_sup]
              partialIso := fun α hα hnot ↦
                y.partialIso α.support ((card_support_le_multisetCard α).trans hα) hnot
              idem := fun α _ p ↦ by
                rw [support_add_nat, support_add_nat, support_smul_pos_nat (Nat.succ_pos 1)]
              shiftPsd := fun p ↦ by
                let w : {α : V × W →₀ ℕ // multisetCard α ≤ t - 1} → _ :=
                  fun α ↦ v ⟨(α.1 + Finsupp.single p 1).support, hcard_p α p⟩
                have hmat : (Matrix.of fun α β : {α : V × W →₀ ℕ // multisetCard α ≤ t - 1} ↦
                    y.val (α.1 + β.1 + Finsupp.single p 1).support) = Matrix.gram ℝ w := by
                  ext α β; simp only [Matrix.of_apply, Matrix.gram_apply, w]
                  rw [hsup_p]; exact hv_eq _ _
                rw [hmat]; exact posSemidef_gram_direct w
              shiftSubPsd := fun p ↦ by
                let w : {α : V × W →₀ ℕ // multisetCard α ≤ t - 1} → _ := fun α ↦
                  v ⟨α.1.support, (card_support_le_multisetCard α.1).trans
                    (le_trans α.2 (Nat.sub_le t 1))⟩ -
                  v ⟨(α.1 + Finsupp.single p 1).support, hcard_p α p⟩
                have hmat : (Matrix.of fun α β : {α : V × W →₀ ℕ // multisetCard α ≤ t - 1} ↦
                    y.val (α.1 + β.1).support - y.val (α.1 + β.1 + Finsupp.single p 1).support) =
                    Matrix.gram ℝ w := by
                  ext α β
                  simp only [Matrix.of_apply, Matrix.gram_apply, w, inner_sub_left, inner_sub_right]
                  have h1 : (α.1 + β.1).support = α.1.support ∪ β.1.support := support_add_nat _ _
                  have h2 : (α.1 + β.1 + Finsupp.single p 1).support =
                      α.1.support ∪ (β.1 + Finsupp.single p 1).support := by
                    simp only [hins_sup, support_add_nat]; ext x; simp
                  have h3 : (α.1 + β.1 + Finsupp.single p 1).support =
                      (α.1 + Finsupp.single p 1).support ∪ β.1.support := by
                    simp only [hins_sup, support_add_nat]; ext x; simp
                  rw [← hv_eq, ← hv_eq, ← hv_eq, ← hv_eq, ← h1, ← h2, ← h3, ← hsup_p]; ring
                rw [hmat]; exact posSemidef_gram_direct w
              zero_eq_one := by simpa using y.empty_eq_one }⟩

/-- Literal shifted PSD condition from `(ao6)` of Appendix A using index bound `2 * t - 2`. -/
@[expose] def LiteralTruncatedShiftPSD (t : ℕ) {V W : Type*} (z : (V × W →₀ ℕ) → ℝ) : Prop :=
  ∀ p : V × W, (Matrix.of fun α β : {α : V × W →₀ ℕ // multisetCard α ≤ 2 * t - 2} ↦
    z (α.1 + β.1 + Finsupp.single p 1)).PosSemidef

lemma literalTruncatedShiftPSD_def (t : ℕ) {V W : Type*} (z : (V × W →₀ ℕ) → ℝ) :
    LiteralTruncatedShiftPSD t z = (∀ p : V × W,
      (Matrix.of fun α β : {α : V × W →₀ ℕ // multisetCard α ≤ 2 * t - 2} ↦
        z (α.1 + β.1 + Finsupp.single p 1)).PosSemidef) := rfl

@[simp, grind =] lemma literalTruncatedShiftPSD_iff {t : ℕ} {V W : Type*} {z : (V × W →₀ ℕ) → ℝ} :
    LiteralTruncatedShiftPSD t z ↔ ∀ p : V × W,
      (Matrix.of fun α β : {α : V × W →₀ ℕ // multisetCard α ≤ 2 * t - 2} ↦
        z (α.1 + β.1 + Finsupp.single p 1)).PosSemidef := Iff.rfl

/-- Counterexample showing that `(ao6)` with the literal index bound `2 * t - 2` fails at
`t = 2` for `G = H = completeGraph (Fin 2)` under the truncated forward map `z`. -/
theorem not_literal_ao6_counterexample :
    ∃ y : LasserreSol 2 (completeGraph (Fin 2)) (completeGraph (Fin 2)),
      ¬ LiteralTruncatedShiftPSD 2
        (fun α ↦ if multisetCard α ≤ 2 * 2 then y.val α.support else 0) := by
  let S : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 1)}
  have hS : (0, (0 : Fin 2)) ∈ S ∧ (0, (1 : Fin 2)) ∉ S ∧
      (1, (0 : Fin 2)) ∉ S ∧ (1, (1 : Fin 2)) ∈ S := by decide
  let y : LasserreSol 2 (completeGraph (Fin 2)) (completeGraph (Fin 2)) :=
    { val := fun I ↦ if I ⊆ S then 1 else 0
      psd := by
        let w : {I : Finset (Fin 2 × Fin 2) // I.card ≤ 2} → ℝ := fun I ↦ if I.1 ⊆ S then 1 else 0
        have hmat : (Matrix.of fun I J : {I : Finset (Fin 2 × Fin 2) // I.card ≤ 2} ↦
            if I.1 ∪ J.1 ⊆ S then (1 : ℝ) else 0) = Matrix.gram ℝ w := by
          ext I J
          simp only [Matrix.of_apply, Matrix.gram_apply, RCLike.inner_apply, conj_trivial, w]
          by_cases hI : I.1 ⊆ S <;> by_cases hJ : J.1 ⊆ S <;> simp [hI, hJ, Finset.union_subset_iff]
        rw [hmat]; exact posSemidef_gram_direct w
      rowSum := fun I _ g ↦ by
        fin_cases g <;> rw [Fin.sum_univ_two] <;> by_cases hI : I ⊆ S <;>
          simp [Finset.insert_subset_iff, hI, hS]
      colSum := fun I _ h ↦ by
        fin_cases h <;> rw [Fin.sum_univ_two] <;> by_cases hI : I ⊆ S <;>
          simp [Finset.insert_subset_iff, hI, hS]
      partialIso := fun I _ hnot ↦ by
        by_cases hI : I ⊆ S
        · exfalso; apply hnot; intro p hp q hq
          have hmem : ∀ r ∈ S, r.1 = r.2 := by decide
          simp [hmem p (hI hp), hmem q (hI hq)]
        · simp [hI]
      empty_eq_one := by simp }
  refine ⟨y, fun hpsd ↦ ?_⟩
  let p : Fin 2 × Fin 2 := (0, 0)
  let α₀ : {α : Fin 2 × Fin 2 →₀ ℕ // multisetCard α ≤ 2 * 2 - 2} := ⟨0, by simp⟩
  let β₀ : {α : Fin 2 × Fin 2 →₀ ℕ // multisetCard α ≤ 2 * 2 - 2} :=
    ⟨2 • Finsupp.single p 1, by simp⟩
  have hne : α₀ ≠ β₀ := fun h ↦ by have h0 := congrArg (fun a ↦ a.1 p) h; simp [α₀, β₀] at h0
  let x : {α : Fin 2 × Fin 2 →₀ ℕ // multisetCard α ≤ 2 * 2 - 2} →₀ ℝ :=
    Finsupp.single α₀ 1 + Finsupp.single β₀ (-2)
  have hnonneg := (hpsd p).2 x
  have h00 : α₀.1 + α₀.1 + Finsupp.single p 1 = Finsupp.single p 1 := by simp [α₀]
  have h01 : α₀.1 + β₀.1 + Finsupp.single p 1 = Finsupp.single p 3 := by
    ext q; simp [α₀, β₀, Finsupp.single_apply]; split_ifs <;> omega
  have h10 : β₀.1 + α₀.1 + Finsupp.single p 1 = Finsupp.single p 3 := by
    rw [add_comm β₀.1 α₀.1]; exact h01
  have h11 : β₀.1 + β₀.1 + Finsupp.single p 1 = Finsupp.single p 5 := by
    ext q; simp [β₀, Finsupp.single_apply]; split_ifs <;> omega
  have hsub : x.support ⊆ ({α₀, β₀} : Finset _) := fun a ha ↦ by
    rcases Finset.mem_union.mp (Finsupp.support_add ha) with h1 | h2
    · exact (Finset.mem_singleton.mp (Finsupp.support_single_subset h1)) ▸
        Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finsupp.support_single_subset h2)
  have hcalc : x.sum (fun i xi ↦ x.sum fun j xj ↦
      star xi * (Matrix.of fun α β : {α : Fin 2 × Fin 2 →₀ ℕ // multisetCard α ≤ 2 * 2 - 2} ↦
        if multisetCard (α.1 + β.1 + Finsupp.single p 1) ≤ 2 * 2 then
          y.val (α.1 + β.1 + Finsupp.single p 1).support else 0) i j * xj) = -3 := by
    rw [Finsupp.sum_of_support_subset x hsub _ (fun _ _ ↦ by simp), Finset.sum_pair hne,
      Finsupp.sum_of_support_subset x hsub _ (fun _ _ ↦ by simp), Finset.sum_pair hne,
      Finsupp.sum_of_support_subset x hsub _ (fun _ _ ↦ by simp), Finset.sum_pair hne]
    simp only [x, Finsupp.add_apply, Finsupp.single_apply, hne, ↓reduceIte, hne.symm,
      add_zero, zero_add, star_trivial, Matrix.of_apply, h00, h01, h10, h11,
      show (2 * 2 : ℕ) = 4 from rfl, multisetCard_single, Finsupp.support_single _ one_ne_zero,
      show ¬ 5 ≤ 4 by omega, y, p, S]; norm_num
  linarith

end AppendixALasserre

section CardinalityAndRealSPlus

universe u

/-- Remark `rem:num-vertices`: if `t ≥ 1` and `G` and `H` admit a level-`t`
$\mathcal{K}$-isomorphism matrix, then `|V(G)| = |V(H)|`. -/
theorem KIsomorphismMatrix.card_eq_card {K : ∀ {ι : Type u}, [Fintype ι] → Matrix ι ι ℂ → Prop}
    {t : ℕ} (ht : 1 ≤ t) {V W : Type u} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (M : KIsomorphismMatrix K t G H) : Fintype.card V = Fintype.card W := by
  have hsum : ((Fintype.card V ^ (2 * t) : ℕ) : ℂ) = ((Fintype.card W ^ (2 * t) : ℕ) : ℂ) := by
    calc ((Fintype.card V ^ (2 * t) : ℕ) : ℂ) = ∑ _g : Fin (2 * t) → V, (1 : ℂ) := by simp
      _ = ∑ g : Fin (2 * t) → V, ∑ h : Fin (2 * t) → W,
            M.mat (splitLeft (fun k ↦ (g k, h k))) (splitRight (fun k ↦ (g k, h k))) :=
            Finset.sum_congr rfl fun g _ ↦ (M.sum_right_eq_one g).symm
      _ = ∑ h : Fin (2 * t) → W, ∑ g : Fin (2 * t) → V,
            M.mat (splitLeft (fun k ↦ (g k, h k))) (splitRight (fun k ↦ (g k, h k))) :=
            Finset.sum_comm
      _ = ∑ _h : Fin (2 * t) → W, (1 : ℂ) := Finset.sum_congr rfl fun h _ ↦ M.sum_left_eq_one h
      _ = ((Fintype.card W ^ (2 * t) : ℕ) : ℂ) := by simp
  exact Nat.pow_left_injective (by omega : 2 * t ≠ 0) (Nat.cast_inj.mp hsum)

/-- Corollary of `KIsomorphismMatrix.card_eq_card` for `KIsomorphic`. -/
theorem KIsomorphic.card_eq_card {K : ∀ {ι : Type u}, [Fintype ι] → Matrix ι ι ℂ → Prop}
    {t : ℕ} (ht : 1 ≤ t) {V W : Type u} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (h : KIsomorphic K t G H) : Nat.card V = Nat.card W := by
  let _ : Fintype V := Fintype.ofFinite V; let _ : Fintype W := Fintype.ofFinite W
  obtain ⟨M⟩ := h; simpa only [Nat.card_eq_fintype_card] using M.card_eq_card ht

/-- Complex $\mathcal{S}_+$-isomorphism is equivalent to real $\mathcal{S}_+$-isomorphism
(averaging a Hermitian PSD certificate with its transpose). -/
theorem kIsomorphic_sPlus_iff_realSPlus (t : ℕ) {V W : Type u} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    KIsomorphic (fun {_} _ ↦ IsSPlus) t G H ↔ KIsomorphic (fun {_} _ ↦ IsRealSPlus) t G H := by
  let _ : Fintype V := Fintype.ofFinite V; let _ : Fintype W := Fintype.ofFinite W
  constructor
  · rintro ⟨M⟩
    let mat' : Matrix (Fin t → V × W) (Fin t → V × W) ℂ := (1 / 2 : ℂ) • (M.mat + M.matᵀ)
    have hmat'_re : ∀ u v, mat' u v = ((M.mat u v).re : ℂ) := fun u v ↦ by
      have hH := congrFun (congrFun M.mem_K.isHermitian v) u
      simp only [Matrix.conjTranspose_apply, Complex.star_def] at hH
      simp only [mat', Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
      rw [← hH, Complex.add_conj]; push_cast; ring
    have hhalf : (0 : ℂ) ≤ (1 / 2 : ℂ) := by
      rw [Complex.nonneg_iff]; exact ⟨by norm_num, by norm_num⟩
    have hre_sum : ∀ {α : Type u} [Fintype α] (f : α → ℂ) (c : ℂ),
        ∑ x : α, f x = c → ∑ x : α, ((f x).re : ℂ) = (c.re : ℂ) := fun f c h ↦ by
      have hm := congrArg Complex.re h; simp only [Complex.re_sum] at hm; exact_mod_cast hm
    refine ⟨{ mat := mat'
              mem_K := ⟨(M.mem_K.add M.mem_K.transpose).smul hhalf, fun u v ↦ by
                rw [hmat'_re u v, Complex.ofReal_im]⟩
              marginal := fun i g h ↦ by
                simp_rw [hmat'_re]
                exact (hre_sum _ _ (M.marginal i g h)).trans (hre_sum _ _ rfl).symm
              sum_right_eq_one := fun g ↦ by
                simp_rw [hmat'_re]; simpa using hre_sum _ 1 (M.sum_right_eq_one g)
              sum_left_eq_one := fun h ↦ by
                simp_rw [hmat'_re]; simpa using hre_sum _ 1 (M.sum_left_eq_one h)
              support_rel := fun g h hrel ↦ by
                rw [hmat'_re, M.support_rel g h hrel, Complex.zero_re, Complex.ofReal_zero]
              perm_symm := fun σ g h ↦ by
                simp_rw [hmat'_re]; exact congrArg (fun z : ℂ ↦ (z.re : ℂ)) (M.perm_symm σ g h) }⟩
  · rintro ⟨M⟩; exact ⟨⟨M.mat, M.mem_K.1, M.marginal, M.sum_right_eq_one, M.sum_left_eq_one,
      M.support_rel, M.perm_symm⟩⟩

end CardinalityAndRealSPlus

section LasserreKIsomorphicEquiv

universe u

private def pairSet {V W : Type*} [DecidableEq V] [DecidableEq W] {k : ℕ}
    (f : Fin k → V × W) : Finset (V × W) := Finset.univ.image f

private lemma card_pairSet_le {V W : Type*} [DecidableEq V] [DecidableEq W] {k : ℕ}
    (f : Fin k → V × W) : (pairSet f).card ≤ k := Finset.card_image_le.trans (by simp)

private lemma pairSet_concatTuple {V W : Type*} [DecidableEq V] [DecidableEq W] {t : ℕ}
    (u v : Fin t → V × W) : pairSet (concatTuple u v) = pairSet u ∪ pairSet v := by
  ext p; simp only [pairSet, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union]
  exact ⟨fun ⟨k, hk⟩ ↦ match h : (joinFin t).symm k with
      | .inl a => .inl ⟨a, by simpa [(Equiv.symm_apply_eq (joinFin t)).mp h] using hk⟩
      | .inr b => .inr ⟨b, by simpa [(Equiv.symm_apply_eq (joinFin t)).mp h] using hk⟩,
    fun h ↦ h.elim (fun ⟨a, ha⟩ ↦ ⟨joinFin t (.inl a), by simpa using ha⟩)
      (fun ⟨b, hb⟩ ↦ ⟨joinFin t (.inr b), by simpa using hb⟩)⟩

private lemma pairSet_perm {V W : Type*} [DecidableEq V] [DecidableEq W] {k : ℕ}
    (σ : Equiv.Perm (Fin k)) (f : Fin k → V × W) : pairSet (f ∘ σ) = pairSet f := by
  ext p; simp only [pairSet, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨σ a, ha⟩, fun ⟨a, ha⟩ ↦ ⟨σ.symm a, by simp [ha]⟩⟩

private def splitTupleEquiv {α : Type*} (t : ℕ) : (Fin (2 * t) → α) ≃ (Fin t → α) × (Fin t → α) :=
  ⟨fun f ↦ (splitLeft f, splitRight f), fun ff ↦ concatTuple ff.1 ff.2, concatTuple_split,
    fun ff ↦ Prod.ext (splitLeft_concatTuple ff.1 ff.2) (splitRight_concatTuple ff.1 ff.2)⟩

private lemma splitLeft_eq {α : Type*} {t : ℕ} (w : Fin (2 * t) → α) (i : Fin t) :
    splitLeft w i = w (joinFin t (.inl i)) := rfl
private lemma splitRight_eq {α : Type*} {t : ℕ} (w : Fin (2 * t) → α) (i : Fin t) :
    splitRight w i = w (joinFin t (.inr i)) := rfl

private lemma lasserreSol_nonempty_iff {t : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (y : LasserreSol t G H) : Nonempty V ↔ Nonempty W :=
  ⟨fun ⟨g⟩ ↦ by_contra fun hW ↦ by
    have : IsEmpty W := not_nonempty_iff.mp hW; have h0 := y.rowSum ∅ (by simp) g
    simp [y.empty_eq_one] at h0,
   fun ⟨h⟩ ↦ by_contra fun hV ↦ by
    have : IsEmpty V := not_nonempty_iff.mp hV; have h0 := y.colSum ∅ (by simp) h
    simp [y.empty_eq_one] at h0⟩

private noncomputable def lasserreSol_of_isEmpty {t : ℕ} {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [IsEmpty V] [IsEmpty W]
    (G : SimpleGraph V) (H : SimpleGraph W) : LasserreSol t G H :=
  ⟨fun _ ↦ 1, by
    let w : {I : Finset (V × W) // I.card ≤ t} → ℝ := fun _ ↦ 1
    have hmat : (Matrix.of fun _ _ : {I : Finset (V × W) // I.card ≤ t} ↦ (1 : ℝ)) =
        Matrix.gram ℝ w := by ext _ _; simp [Matrix.gram_apply, w]
    rw [hmat]; exact posSemidef_gram_direct w,
    fun _ _ g ↦ isEmptyElim g, fun _ _ h ↦ isEmptyElim h,
    fun _ _ hnot ↦ False.elim (hnot fun p _ ↦ isEmptyElim p.1), rfl⟩

private noncomputable def kIsomorphismMatrix_of_isEmpty {t : ℕ} (ht : 1 ≤ t) {V W : Type u}
    [Fintype V] [Fintype W] [IsEmpty V] [IsEmpty W] (G : SimpleGraph V) (H : SimpleGraph W) :
    KIsomorphismMatrix (fun {_} _ ↦ IsDNN) t G H :=
  ⟨0, ⟨Matrix.PosSemidef.zero, fun i _ ↦ isEmptyElim ((i ⟨0, ht⟩).1)⟩,
    fun _ g _ ↦ isEmptyElim (g ⟨0, by omega⟩), fun g ↦ isEmptyElim (g ⟨0, by omega⟩),
    fun h ↦ isEmptyElim (h ⟨0, by omega⟩), fun g _ _ ↦ isEmptyElim (g ⟨0, by omega⟩),
    fun _ g _ ↦ isEmptyElim (g ⟨0, by omega⟩)⟩

private lemma pairSet_comp_update {t : ℕ} {V W : Type*} [DecidableEq V] [DecidableEq W]
    (e : Fin t → Fin (2 * t)) (he : Function.Injective e) (f : Fin (2 * t) → V × W)
    (a : Fin t) (q : V × W) : pairSet (fun p ↦ Function.update f (e a) q (e p)) =
      insert q ((Finset.univ.erase a).image fun p ↦ f (e p)) := by
  ext x; simp only [pairSet, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_erase, ne_eq]; constructor
  · rintro ⟨p, rfl⟩; by_cases hpa : p = a
    · subst hpa; exact .inl (by simp)
    · exact .inr ⟨p, ⟨hpa, trivial⟩, by rw [Function.update_of_ne (he.ne hpa)]⟩
  · rintro (rfl | ⟨p, ⟨hpa, _⟩, rfl⟩)
    · exact ⟨a, by simp⟩
    · exact ⟨p, by rw [Function.update_of_ne (he.ne hpa)]⟩

private lemma pairSet_splitLeft_update_inl {t : ℕ} {V W : Type*} [DecidableEq V] [DecidableEq W]
    (f : Fin (2 * t) → V × W) (a : Fin t) (q : V × W) :
    pairSet (splitLeft (Function.update f (joinFin t (.inl a)) q)) =
      insert q ((Finset.univ.erase a).image fun p ↦ f (joinFin t (.inl p))) :=
  pairSet_comp_update _ (fun _ _ h ↦ Sum.inl.inj ((joinFin t).injective h)) f a q

private lemma pairSet_splitRight_update_inr {t : ℕ} {V W : Type*} [DecidableEq V] [DecidableEq W]
    (f : Fin (2 * t) → V × W) (b : Fin t) (q : V × W) :
    pairSet (splitRight (Function.update f (joinFin t (.inr b)) q)) =
      insert q ((Finset.univ.erase b).image fun p ↦ f (joinFin t (.inr p))) :=
  pairSet_comp_update _ (fun _ _ h ↦ Sum.inr.inj ((joinFin t).injective h)) f b q

private lemma lasserreSol_to_kIsomorphismMatrix {t : ℕ} (ht : 1 ≤ t) {V W : Type u}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (y : LasserreSol t G H) :
    ∃ M : KIsomorphismMatrix (fun {_} _ ↦ IsRealSPlus) t G H,
      ∀ u₁ u₂, (M.mat u₁ u₂).re = y.val (pairSet u₁ ∪ pairSet u₂) := by
  classical
  obtain ⟨v, hv⟩ := exists_gram_vectors y.psd
  have hv_eq : ∀ {I J : Finset (V × W)} (hI : I.card ≤ t) (hJ : J.card ≤ t),
      y.val (I ∪ J) = ⟪v ⟨I, hI⟩, v ⟨J, hJ⟩⟫_ℝ := fun hI hJ ↦ (hv ⟨_, hI⟩ ⟨_, hJ⟩).symm
  have hcl1 : ∀ {α : Type u} [Fintype α] [DecidableEq α] (f : α → V × W)
      (hinj : Function.Injective f) (hconst : ∀ x x', (f x).1 = (f x').1 ∨ (f x).2 = (f x').2)
      (I : Finset (V × W)) (hI : I.card ≤ t - 1) (hsum : ∑ x : α, y.val (insert (f x) I) = y.val I),
      (∑ x : α, v ⟨insert (f x) I, (Finset.card_insert_le _ _).trans (by omega)⟩) =
        v ⟨I, le_trans hI (Nat.sub_le t 1)⟩ := fun f hinj hconst I hI hsum ↦
    sum_vec_eq_of_orth_inner
      (fun x ↦ v ⟨insert (f x) I, (Finset.card_insert_le _ _).trans (by omega)⟩)
      (v ⟨I, le_trans hI (Nat.sub_le t 1)⟩) (fun x ↦ y.val (insert (f x) I))
      (fun x x' ↦ by
        rw [← hv_eq]; by_cases hxx : x = x'
        · subst hxx; simp
        · simp only [hxx, ↓reduceIte]
          have := Finset.card_insert_le (f x) I; have := Finset.card_insert_le (f x') I
          exact y.partialIso _ ((Finset.card_union_le _ _).trans (by omega)) fun hiso ↦ by
            have hrel := hiso (f x) (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
              (f x') (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
            rcases hconst x x' with h1 | h2
            · exact hxx (hinj (Prod.ext h1 (hrel.1.mp h1)))
            · exact hxx (hinj (Prod.ext (hrel.1.mpr h2) h2)))
      (fun x ↦ by rw [← hv_eq, show I ∪ insert (f x) I = insert (f x) I by ext p; simp])
      (by rw [← hv_eq, Finset.union_idempotent]; exact hsum)
  have hcl1_col : ∀ {I : Finset (V × W)} (hI : I.card ≤ t - 1) (h : W),
      (∑ g : V, v ⟨insert (g, h) I, (Finset.card_insert_le _ _).trans (by omega)⟩) =
        v ⟨I, le_trans hI (Nat.sub_le t 1)⟩ := fun {I} hI h ↦
    hcl1 (fun g ↦ (g, h)) (fun _ _ e ↦ (Prod.mk.inj e).1) (fun _ _ ↦ .inr rfl) I hI
      (y.colSum I (by omega) h)
  have hcl1_row : ∀ {I : Finset (V × W)} (hI : I.card ≤ t - 1) (g : V),
      (∑ h : W, v ⟨insert (g, h) I, (Finset.card_insert_le _ _).trans (by omega)⟩) =
        v ⟨I, le_trans hI (Nat.sub_le t 1)⟩ := fun {I} hI g ↦
    hcl1 (fun h ↦ (g, h)) (fun _ _ e ↦ (Prod.mk.inj e).2) (fun _ _ ↦ .inl rfl) I hI
      (y.rowSum I (by omega) g)
  have h0 : (∅ : Finset (V × W)).card ≤ t := Nat.zero_le t
  have hsum_all_W : ∀ g₀ : Fin t → V,
      (∑ h₀ : Fin t → W, v ⟨pairSet (fun i ↦ (g₀ i, h₀ i)), card_pairSet_le _⟩) = v ⟨∅, h0⟩ :=
    fun g₀ ↦ sum_all_pair_vec ht v (fun i w ↦ (g₀ i, w)) (fun _ hI k ↦ hcl1_row hI (g₀ k))
  have hsum_all_V : ∀ h₀ : Fin t → W,
      (∑ g₀ : Fin t → V, v ⟨pairSet (fun i ↦ (g₀ i, h₀ i)), card_pairSet_le _⟩) = v ⟨∅, h0⟩ :=
    fun h₀ ↦ sum_all_pair_vec ht v (fun i v₀ ↦ (v₀, h₀ i)) (fun _ hI k ↦ hcl1_col hI (h₀ k))
  let matR : Matrix (Fin t → V × W) (Fin t → V × W) ℝ :=
    Matrix.of fun u₁ u₂ ↦ y.val (pairSet u₁ ∪ pairSet u₂)
  let matC : Matrix (Fin t → V × W) (Fin t → V × W) ℂ := matR.map Complex.ofReal
  have hM_marg : ∀ (i : Fin (2 * t)) (g : Fin (2 * t) → V) (h : Fin (2 * t) → W),
      (∑ v₀ : V, y.val (pairSet (splitLeft (fun k ↦ (Function.update g i v₀ k, h k))) ∪
          pairSet (splitRight (fun k ↦ (Function.update g i v₀ k, h k))))) =
      (∑ w₀ : W, y.val (pairSet (splitLeft (fun k ↦ (g k, Function.update h i w₀ k))) ∪
          pairSet (splitRight (fun k ↦ (g k, Function.update h i w₀ k))))) := fun i g h ↦ by
    let f : Fin (2 * t) → V × W := fun k ↦ (g k, h k)
    have hfV : ∀ v₀, (fun k ↦ (Function.update g i v₀ k, h k)) = Function.update f i (v₀, h i) :=
      fun v₀ ↦ by ext k <;> by_cases hk : k = i <;> simp [f, hk]
    have hfW : ∀ w₀, (fun k ↦ (g k, Function.update h i w₀ k)) = Function.update f i (g i, w₀) :=
      fun w₀ ↦ by ext k <;> by_cases hk : k = i <;> simp [f, hk]
    simp_rw [hfV, hfW]; rcases hi : (joinFin t).symm i with a | b
    · obtain rfl := (Equiv.symm_apply_eq (joinFin t)).mp hi
      let I : Finset (V × W) := (Finset.univ.erase a).image fun p ↦ f (joinFin t (.inl p))
      let J : Finset (V × W) := pairSet (splitRight f)
      have hI : I.card ≤ t - 1 := Finset.card_image_le.trans (by simp)
      have hJ : J.card ≤ t := card_pairSet_le _
      have hR : ∀ q, pairSet (splitRight (Function.update f (joinFin t (.inl a)) q)) = J :=
        fun q ↦ by ext x; simp [pairSet, splitRight_eq, J]
      simp_rw [pairSet_splitLeft_update_inl, hR]
      calc ∑ v₀ : V, y.val (insert (v₀, h (joinFin t (.inl a))) I ∪ J)
          = ⟪∑ v₀ : V, v ⟨insert (v₀, h (joinFin t (.inl a))) I,
              (Finset.card_insert_le _ _).trans (by omega)⟩, v ⟨J, hJ⟩⟫_ℝ := by
              rw [sum_inner]; exact Finset.sum_congr rfl fun _ _ ↦ hv_eq _ _
        _ = ⟪∑ w₀ : W, v ⟨insert (g (joinFin t (.inl a)), w₀) I,
              (Finset.card_insert_le _ _).trans (by omega)⟩, v ⟨J, hJ⟩⟫_ℝ := by
              rw [hcl1_col hI _, hcl1_row hI _]
        _ = ∑ w₀ : W, y.val (insert (g (joinFin t (.inl a)), w₀) I ∪ J) := by
              rw [sum_inner]; exact Finset.sum_congr rfl fun _ _ ↦ (hv_eq _ _).symm
    · obtain rfl := (Equiv.symm_apply_eq (joinFin t)).mp hi
      let I : Finset (V × W) := pairSet (splitLeft f)
      let J : Finset (V × W) := (Finset.univ.erase b).image fun p ↦ f (joinFin t (.inr p))
      have hI : I.card ≤ t := card_pairSet_le _
      have hJ : J.card ≤ t - 1 := Finset.card_image_le.trans (by simp)
      have hL : ∀ q, pairSet (splitLeft (Function.update f (joinFin t (.inr b)) q)) = I :=
        fun q ↦ by ext x; simp [pairSet, splitLeft_eq, I]
      simp_rw [hL, pairSet_splitRight_update_inr]
      calc ∑ v₀ : V, y.val (I ∪ insert (v₀, h (joinFin t (.inr b))) J)
          = ⟪v ⟨I, hI⟩, ∑ v₀ : V, v ⟨insert (v₀, h (joinFin t (.inr b))) J,
              (Finset.card_insert_le _ _).trans (by omega)⟩⟫_ℝ := by
              rw [inner_sum]; exact Finset.sum_congr rfl fun _ _ ↦ hv_eq _ _
        _ = ⟪v ⟨I, hI⟩, ∑ w₀ : W, v ⟨insert (g (joinFin t (.inr b)), w₀) J,
              (Finset.card_insert_le _ _).trans (by omega)⟩⟫_ℝ := by
              rw [hcl1_col hJ _, hcl1_row hJ _]
        _ = ∑ w₀ : W, y.val (I ∪ insert (g (joinFin t (.inr b)), w₀) J) := by
              rw [inner_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (hv_eq _ _).symm
  have hsum_split : ∀ {α : Type u} [Fintype α] (pairL pairR : Fin t → α → V × W),
      (∑ x : Fin t → α, v ⟨pairSet (fun i ↦ pairL i (x i)), card_pairSet_le _⟩) = v ⟨∅, h0⟩ →
      (∑ x : Fin t → α, v ⟨pairSet (fun j ↦ pairR j (x j)), card_pairSet_le _⟩) = v ⟨∅, h0⟩ →
      (∑ p : Fin (2 * t) → α, y.val (pairSet (fun i ↦ pairL i (splitLeft p i)) ∪
          pairSet (fun j ↦ pairR j (splitRight p j)))) = 1 := fun {α} _ pairL pairR hallL hallR ↦ by
    refine (Fintype.sum_equiv (splitTupleEquiv t) _ (fun xx ↦
      y.val (pairSet (fun i ↦ pairL i (xx.1 i)) ∪ pairSet (fun j ↦ pairR j (xx.2 j))))
      (fun _ ↦ rfl)).trans ?_; rw [Fintype.sum_prod_type]
    have hinner : (∑ x₁ : Fin t → α, ∑ x₂ : Fin t → α,
        y.val (pairSet (fun i ↦ pairL i (x₁ i)) ∪ pairSet (fun j ↦ pairR j (x₂ j)))) =
        ⟪∑ x₁ : Fin t → α, v ⟨pairSet (fun i ↦ pairL i (x₁ i)), card_pairSet_le _⟩,
          ∑ x₂ : Fin t → α, v ⟨pairSet (fun j ↦ pairR j (x₂ j)), card_pairSet_le _⟩⟫_ℝ := by
      rw [sum_inner]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [inner_sum]; exact Finset.sum_congr rfl fun _ _ ↦ hv_eq _ _
    rw [hinner, hallL, hallR, ← hv_eq h0 h0, Finset.union_self, y.empty_eq_one]
  refine ⟨{
    mat := matC
    mem_K := ⟨posSemidef_ofReal_map (y.psd.submatrix
      (fun u : Fin t → V × W ↦ ⟨pairSet u, card_pairSet_le u⟩)), fun _ _ ↦ by simp [matC]⟩
    marginal := fun i g h ↦ by
      simp only [matC, Matrix.map_apply, matR, Matrix.of_apply]; norm_cast; exact hM_marg i g h
    sum_right_eq_one := fun g ↦ by
      simp only [matC, Matrix.map_apply, matR, Matrix.of_apply]; norm_cast
      exact hsum_split (fun i w ↦ (splitLeft g i, w)) (fun j w ↦ (splitRight g j, w))
        (hsum_all_W (splitLeft g)) (hsum_all_W (splitRight g))
    sum_left_eq_one := fun h ↦ by
      simp only [matC, Matrix.map_apply, matR, Matrix.of_apply]; norm_cast
      exact hsum_split (fun i v₀ ↦ (v₀, splitLeft h i)) (fun j v₀ ↦ (v₀, splitRight h j))
        (hsum_all_V (splitLeft h)) (hsum_all_V (splitRight h))
    support_rel := fun g h hrel ↦ by
      simp only [matC, Matrix.map_apply, matR, Matrix.of_apply, Complex.ofReal_eq_zero]
      rw [← pairSet_concatTuple, concatTuple_split]
      apply y.partialIso _ (card_pairSet_le _); rwa [pairSet, isPartialIso_image_eq_iff_sameRelType]
    perm_symm := fun σ g h ↦ by
      simp only [matC, Matrix.map_apply, matR, Matrix.of_apply]; congr 2
      rw [← pairSet_concatTuple, ← pairSet_concatTuple, concatTuple_split, concatTuple_split]
      exact (pairSet_perm σ (fun k ↦ (g k, h k))).symm
  }, fun u₁ u₂ ↦ by simp [matC, matR]⟩

private lemma marginal_sum_W_eq_of_eqOn {K : ∀ {ι : Type u}, [Fintype ι] → Matrix ι ι ℂ → Prop}
    {t : ℕ} {V W : Type u} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (M : KIsomorphismMatrix K t G H) (S : Finset (Fin (2 * t)))
    (g₁ g₂ : Fin (2 * t) → V) (hg : ∀ i, i ∉ S → g₁ i = g₂ i) (h : Fin (2 * t) → W) :
    (∑ f : S → W, let h' := fun i ↦ if hi : i ∈ S then f ⟨i, hi⟩ else h i
      M.mat (splitLeft (fun k ↦ (g₁ k, h' k))) (splitRight (fun k ↦ (g₁ k, h' k)))) =
    (∑ f : S → W, let h' := fun i ↦ if hi : i ∈ S then f ⟨i, hi⟩ else h i
      M.mat (splitLeft (fun k ↦ (g₂ k, h' k))) (splitRight (fun k ↦ (g₂ k, h' k)))) := by
  classical
  induction S using Finset.induction_on generalizing g₁ h with
  | empty => have heq : g₁ = g₂ := funext fun i ↦ hg i (Finset.notMem_empty i); subst heq; rfl
  | @insert a S ha ih =>
    have hupd_eq : ∀ (f' : ↥S → W) (w : W) (k : Fin (2 * t)),
        (if hi : k ∈ S then f' ⟨k, hi⟩ else Function.update h a w k) =
          Function.update (fun i ↦ if hi : i ∈ S then f' ⟨i, hi⟩ else h i) a w k :=
      fun f' w k ↦ by by_cases hka : k = a <;> simp [hka, ha]
    have hsplit : ∀ (g : Fin (2 * t) → V),
        (∑ f : ↥(insert a S) → W,
          let h' := fun i ↦ if hi : i ∈ insert a S then f ⟨i, hi⟩ else h i
          M.mat (splitLeft (fun k ↦ (g k, h' k))) (splitRight (fun k ↦ (g k, h' k)))) =
        ∑ w : W, ∑ f' : ↥S → W,
          let hB := fun i ↦ if hi : i ∈ S then f' ⟨i, hi⟩ else Function.update h a w i
          M.mat (splitLeft (fun k ↦ (g k, hB k))) (splitRight (fun k ↦ (g k, hB k))) := fun g ↦ by
      rw [Fintype.sum_equiv (insertFunEquiv a ha) _ (fun wf ↦
          let h' := fun i ↦ if hi : i ∈ insert a S then
            (insertFunEquiv a ha).symm wf ⟨i, hi⟩ else h i
          M.mat (splitLeft (fun k ↦ (g k, h' k))) (splitRight (fun k ↦ (g k, h' k))))
          (fun _ ↦ by simp only [Equiv.symm_apply_apply]), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun f' _ ↦ ?_
      have heq : (fun i ↦ if hi : i ∈ insert a S then
          (insertFunEquiv a ha).symm (w, f') ⟨i, hi⟩ else h i) =
          (fun i ↦ if hi : i ∈ S then f' ⟨i, hi⟩ else Function.update h a w i) := by
        ext i; by_cases hia : i = a
        · subst hia; simp [insertFunEquiv, ha]
        · by_cases hiS : i ∈ S <;> simp [insertFunEquiv, hia, hiS]
      rw [heq]
    let g₁' : Fin (2 * t) → V := Function.update g₁ a (g₂ a)
    have hstep : ∀ f' : ↥S → W,
        (∑ w : W, M.mat (splitLeft (fun k ↦ (g₁ k, if hi : k ∈ S then f' ⟨k, hi⟩ else
            Function.update h a w k))) (splitRight (fun k ↦ (g₁ k, if hi : k ∈ S then
            f' ⟨k, hi⟩ else Function.update h a w k)))) =
        ∑ w : W, M.mat (splitLeft (fun k ↦ (g₁' k, if hi : k ∈ S then f' ⟨k, hi⟩ else
            Function.update h a w k))) (splitRight (fun k ↦ (g₁' k, if hi : k ∈ S then
            f' ⟨k, hi⟩ else Function.update h a w k))) := fun f' ↦ by
      let hBase0 : Fin (2 * t) → W := fun i ↦ if hi : i ∈ S then f' ⟨i, hi⟩ else h i
      simp_rw [hupd_eq f']; rw [← M.marginal a g₁ hBase0, ← M.marginal a g₁' hBase0]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [show Function.update g₁ a v = Function.update g₁' a v by
        ext k; by_cases hka : k = a <;> simp [g₁', hka]]
    have hg' : ∀ i, i ∉ S → g₁' i = g₂ i := fun i hiS ↦ by
      by_cases hia : i = a
      · subst hia; simp [g₁']
      · simp [g₁', hia, hg i (by simp [hia, hiS])]
    refine (hsplit g₁).trans ?_
    rw [Finset.sum_comm, Finset.sum_congr rfl fun f' _ ↦ hstep f', Finset.sum_comm]
    exact (Finset.sum_congr rfl fun w _ ↦ ih g₁' hg' (Function.update h a w)).trans (hsplit g₂).symm

private lemma same_image_update_dup {K : ∀ {ι : Type u}, [Fintype ι] → Matrix ι ι ℂ → Prop}
    {t : ℕ} {V W : Type u} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (M : KIsomorphismMatrix K t G H) (z : Fin (2 * t) → V × W) {i j k : Fin (2 * t)}
    (hij : i ≠ j) (hik : i ≠ k) (hz : z i = z j) :
    M.mat (splitLeft z) (splitRight z) =
      M.mat (splitLeft (Function.update z i (z k))) (splitRight (Function.update z i (z k))) := by
  classical
  let g : Fin (2 * t) → V := fun r ↦ (z r).1; let h : Fin (2 * t) → W := fun r ↦ (z r).2
  have hsingle : ∀ (g' : Fin (2 * t) → V) (w₀ : W) (j' : Fin (2 * t)),
      i ≠ j' → g' i = g' j' → h j' = w₀ →
      M.mat (splitLeft fun r ↦ (g' r, Function.update h i w₀ r))
        (splitRight fun r ↦ (g' r, Function.update h i w₀ r)) =
      ∑ w : W, M.mat (splitLeft fun r ↦ (g' r, Function.update h i w r))
        (splitRight fun r ↦ (g' r, Function.update h i w r)) := fun g' w₀ j' hij' hg' hh' ↦ by
    rw [Finset.sum_eq_single w₀]
    · intro w _ hne; apply M.support_rel; intro hrel
      have hhw := (hrel i j').1.mp hg'
      simp only [Function.update_self, Function.update_of_ne hij'.symm, hh'] at hhw; exact hne hhw
    · simp
  have h1 : M.mat (splitLeft z) (splitRight z) =
      ∑ w : W, M.mat (splitLeft fun r ↦ (g r, Function.update h i w r))
        (splitRight fun r ↦ (g r, Function.update h i w r)) := by
    have hz1 : z = fun r ↦ (g r, Function.update h i (h i) r) :=
      funext fun r ↦ by by_cases hr : r = i <;> simp [g, h, hr]
    rw [hz1]; exact hsingle g (h i) j hij (congrArg Prod.fst hz) (congrArg Prod.snd hz).symm
  have h2 : M.mat (splitLeft (Function.update z i (z k)))
      (splitRight (Function.update z i (z k))) =
      ∑ w : W, M.mat (splitLeft fun r ↦ (Function.update g i (g k) r, Function.update h i w r))
        (splitRight fun r ↦ (Function.update g i (g k) r, Function.update h i w r)) := by
    have hz2 : Function.update z i (z k) =
        fun r ↦ (Function.update g i (g k) r, Function.update h i (h k) r) :=
      funext fun r ↦ by by_cases hr : r = i <;> simp [g, h, hr]
    rw [hz2]; exact hsingle (Function.update g i (g k)) (h k) k hik (by simp [g, hik.symm]) rfl
  rw [h1, h2, ← M.marginal i g h, ← M.marginal i (Function.update g i (g k)) h]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [show Function.update g i v = Function.update (Function.update g i (g k)) i v by
    ext r; by_cases hr : r = i <;> simp [hr]]

private lemma same_image_invariant {K : ∀ {ι : Type u}, [Fintype ι] → Matrix ι ι ℂ → Prop}
    {t : ℕ} (ht : 1 ≤ t) {V W : Type u} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (M : KIsomorphismMatrix K t G H)
    {z₁ z₂ : Fin (2 * t) → V × W} (him : Finset.univ.image z₁ = Finset.univ.image z₂) :
    M.mat (splitLeft z₁) (splitRight z₁) = M.mat (splitLeft z₂) (splitRight z₂) := by
  classical
  let S : Finset (V × W) := Finset.univ.image z₁
  have hS_ne : S.Nonempty := ⟨z₁ ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hS_card : S.card ≤ 2 * t := Finset.card_image_le.trans (by simp)
  have hS_pos : 0 < S.card := hS_ne.card_pos
  let enumS : Fin S.card ≃ S := S.equivFin.symm
  let zCan : Fin (2 * t) → V × W := fun r ↦
    if hr : r.1 < S.card then (enumS ⟨r.1, hr⟩).1 else (enumS ⟨0, hS_pos⟩).1
  have hpass1 : ∀ m : ℕ, ∀ w : Fin (2 * t) → V × W, Finset.univ.image w = S →
      (Finset.univ.filter fun r : Fin (2 * t) ↦ r.1 < S.card ∧ w r ≠ zCan r).card = m →
      ∃ w' : Fin (2 * t) → V × W, Finset.univ.image w' = S ∧
        (∀ r : Fin (2 * t), r.1 < S.card → w' r = zCan r) ∧
        M.mat (splitLeft w) (splitRight w) = M.mat (splitLeft w') (splitRight w') := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ihm =>
      intro w hwS hm; by_cases hm0 : m = 0
      · subst hm0; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hm
        exact ⟨w, hwS, fun r hr ↦ by_contra fun hne ↦ hm (Finset.mem_univ r) ⟨hr, hne⟩, rfl⟩
      · obtain ⟨r, hr⟩ := Finset.card_pos.mp (hm ▸ Nat.pos_of_ne_zero hm0)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (by rw [hwS]; simp [zCan, hr.1] : zCan r ∈ _)
        have hrj : r ≠ j := fun h ↦ hr.2 (h ▸ hj)
        let σ := Equiv.swap r j; let w' : Fin (2 * t) → V × W := fun k ↦ w (σ k)
        have hw'S : Finset.univ.image w' = S := by
          rw [← hwS]; ext p; simp only [Finset.mem_image, Finset.mem_univ, true_and, w']
          exact ⟨fun ⟨a, ha⟩ ↦ ⟨σ a, ha⟩, fun ⟨a, ha⟩ ↦ ⟨σ.symm a, by simp [ha]⟩⟩
        let P := Finset.univ.filter fun k : Fin (2 * t) ↦ k.1 < S.card ∧ w k ≠ zCan k
        let P' := Finset.univ.filter fun k : Fin (2 * t) ↦ k.1 < S.card ∧ w' k ≠ zCan k
        have hsub : P' ⊆ P.erase r := fun k hk ↦ by
          simp only [P', Finset.mem_filter, Finset.mem_univ, true_and, w'] at hk
          have hkr : k ≠ r := fun h ↦ by subst h; simp [σ, hj] at hk
          refine Finset.mem_erase.mpr ⟨hkr, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk.1, ?_⟩⟩
          by_cases hkj : k = j
          · subst hkj; rw [hj]; intro heq; simp only [zCan, hr.1, hk.1, ↓reduceDIte] at heq
            exact hrj (Fin.ext (congrArg (Fin.val : Fin S.card → ℕ)
              (enumS.injective (Subtype.ext heq))))
          · simp only [σ, Equiv.swap_apply_of_ne_of_ne hkr hkj] at hk; exact hk.2
        have hlt : P'.card < m := hm ▸ lt_of_le_of_lt (Finset.card_le_card hsub)
          (Finset.card_erase_lt_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩))
        obtain ⟨w'', hw''S, hw''pre, hmat⟩ := ihm P'.card hlt w' hw'S rfl
        exact ⟨w'', hw''S, hw''pre, (M.perm_symm σ (fun k ↦ (w k).1) (fun k ↦ (w k).2)).trans hmat⟩
  have hpass2 : ∀ n : ℕ, ∀ w : Fin (2 * t) → V × W, Finset.univ.image w = S →
      (∀ r : Fin (2 * t), r.1 < S.card → w r = zCan r) →
      (Finset.univ.filter fun r : Fin (2 * t) ↦ w r ≠ zCan r).card = n →
      M.mat (splitLeft w) (splitRight w) = M.mat (splitLeft zCan) (splitRight zCan) := by
    intro n; induction n with
    | zero =>
      intro w _ _ hcard0; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard0
      rw [show w = zCan from funext fun r ↦ by_contra fun hne ↦ hcard0 (Finset.mem_univ r) hne]
    | succ n ihn =>
      intro w hwS hwpre hcardn
      obtain ⟨r, hr⟩ := Finset.card_pos.mp (by rw [hcardn]; exact Nat.succ_pos n)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have hr_ge : S.card ≤ r.1 := by_contra fun hlt ↦ hr (hwpre r (Nat.lt_of_not_le hlt))
      let s : Fin S.card := enumS.symm ⟨w r, hwS ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩
      let j : Fin (2 * t) := ⟨s.1, lt_of_lt_of_le s.isLt hS_card⟩
      have hrij : r ≠ j := fun h ↦ by
        have hv : r.1 = s.1 := congrArg Fin.val h; have := s.isLt; omega
      have hwj : w r = w j := by rw [hwpre j s.isLt]; simp [zCan, s.isLt, j, s]
      let k₀ : Fin (2 * t) := ⟨0, by omega⟩
      have hrk₀ : r ≠ k₀ := fun h ↦ by have hv : r.1 = 0 := congrArg Fin.val h; omega
      have hwk₀ : w k₀ = zCan r := by
        rw [hwpre k₀ hS_pos]; simp [zCan, hS_pos, Nat.not_lt.mpr hr_ge, k₀]
      rw [same_image_update_dup M w hrij hrk₀ hwj]
      let w' := Function.update w r (w k₀)
      have hw'S : Finset.univ.image w' = S := by
        rw [← hwS]; ext p; simp only [Finset.mem_image, Finset.mem_univ, true_and, w']; constructor
        · rintro ⟨q, rfl⟩; by_cases hqr : q = r
          · subst hqr; exact ⟨k₀, by simp⟩
          · exact ⟨q, by simp [Function.update_of_ne hqr]⟩
        · rintro ⟨q, rfl⟩; by_cases hqr : q = r
          · subst hqr; exact ⟨j, by simp [Function.update_of_ne hrij.symm, hwj]⟩
          · exact ⟨q, by simp [Function.update_of_ne hqr]⟩
      have hw'pre : ∀ q : Fin (2 * t), q.1 < S.card → w' q = zCan q := fun q hq ↦ by
        simp [w', Function.update_of_ne (show q ≠ r from fun h ↦ by omega), hwpre q hq]
      have hw'card : (Finset.univ.filter fun q : Fin (2 * t) ↦ w' q ≠ zCan q).card = n := by
        have hsub : Finset.univ.filter (fun q : Fin (2 * t) ↦ w q ≠ zCan q) =
            insert r (Finset.univ.filter fun q : Fin (2 * t) ↦ w' q ≠ zCan q) := by
          ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, w']
          by_cases hqr : q = r <;> simp [hqr, hr, hwk₀]
        rw [hsub, Finset.card_insert_of_notMem (by simp [w', hwk₀])] at hcardn; omega
      exact ihn w' hw'S hw'pre hw'card
  have hred : ∀ z : Fin (2 * t) → V × W, Finset.univ.image z = S →
      M.mat (splitLeft z) (splitRight z) = M.mat (splitLeft zCan) (splitRight zCan) := fun z hz ↦ by
    obtain ⟨w, hwS, hwpre, hmat⟩ := hpass1 _ z hz rfl; exact hmat.trans (hpass2 _ w hwS hwpre rfl)
  exact (hred z₁ rfl).trans (hred z₂ him.symm).symm

private def tailPred (t k : ℕ) : Fin (2 * t) → Bool :=
  concatTuple (fun j : Fin t ↦ decide (k ≤ j.1)) (fun j : Fin t ↦ decide (k ≤ j.1))

private noncomputable def kIsoPadTuple {t : ℕ} {V W : Type*} (I : Finset (V × W)) (_hI : I.card ≤ t)
    (g' : {j : Fin t // I.card ≤ j.1} → V) (h' : {j : Fin t // I.card ≤ j.1} → W) :
    Fin t → V × W := fun j ↦
  if hj : j.1 < I.card then (I.equivFin.symm ⟨j.1, hj⟩).1
  else (g' ⟨j, Nat.le_of_not_lt hj⟩, h' ⟨j, Nat.le_of_not_lt hj⟩)

private noncomputable def kIsoGramVec {t : ℕ} {V W : Type*} [Fintype W]
    (v : (Fin t → V × W) → EuclideanSpace ℝ (Fin t → V × W)) (I : Finset (V × W)) (hI : I.card ≤ t)
    (g' : {j : Fin t // I.card ≤ j.1} → V) : EuclideanSpace ℝ (Fin t → V × W) :=
  ∑ h' : {j : Fin t // I.card ≤ j.1} → W, v (kIsoPadTuple I hI g' h')

private lemma kIsoGramVec_indep {t : ℕ} {V W : Type u} [Fintype V] [Fintype W] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} (M : KIsomorphismMatrix (fun {_} _ ↦ IsRealSPlus) t G H)
    (v : (Fin t → V × W) → EuclideanSpace ℝ (Fin t → V × W))
    (hv_eq : ∀ u w : Fin t → V × W, (M.mat u w).re = ⟪v u, v w⟫_ℝ)
    (hMR_eq : ∀ u w : Fin t → V × W, M.mat u w = ((M.mat u w).re : ℂ))
    (I : Finset (V × W)) (hI : I.card ≤ t) (g₁ g₂ : {j : Fin t // I.card ≤ j.1} → V) :
    kIsoGramVec v I hI g₁ = kIsoGramVec v I hI g₂ := by
  let S : Finset (Fin (2 * t)) := Finset.univ.filter fun k ↦ tailPred t I.card k = true
  have hS_iff : ∀ k, k ∈ S ↔ tailPred t I.card k = true := fun k ↦
    ⟨fun hk ↦ (Finset.mem_filter.mp hk).2, fun hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  have hS_inl : ∀ j : Fin t, joinFin t (.inl j) ∈ S ↔ I.card ≤ j.1 := fun j ↦ by
    rw [hS_iff]; simp [tailPred]
  have hS_inr : ∀ j : Fin t, joinFin t (.inr j) ∈ S ↔ I.card ≤ j.1 := fun j ↦ by
    rw [hS_iff]; simp [tailPred]
  let wHalf (j : Fin t) : W :=
    if hj : j.1 < I.card then (I.equivFin.symm ⟨j.1, hj⟩).1.2 else Classical.arbitrary W
  let hDef : Fin (2 * t) → W := concatTuple wHalf wHalf
  let gHalf (g' : {j : Fin t // I.card ≤ j.1} → V) (j : Fin t) : V :=
    if hj : j.1 < I.card then (I.equivFin.symm ⟨j.1, hj⟩).1.1 else g' ⟨j, Nat.le_of_not_lt hj⟩
  let mkG (ga gb : {j : Fin t // I.card ≤ j.1} → V) : Fin (2 * t) → V :=
    concatTuple (gHalf ga) (gHalf gb)
  let eS : (↥S → W) ≃ ({j : Fin t // I.card ≤ j.1} → W) × ({j : Fin t // I.card ≤ j.1} → W) :=
    { toFun := fun f ↦ (fun j ↦ f ⟨joinFin t (.inl j.1), (hS_inl j.1).mpr j.2⟩,
        fun j ↦ f ⟨joinFin t (.inr j.1), (hS_inr j.1).mpr j.2⟩)
      invFun := fun hh k ↦ match hkm : (joinFin t).symm k.1 with
        | .inl j => hh.1 ⟨j, (hS_inl j).mp (((Equiv.symm_apply_eq (joinFin t)).mp hkm).symm ▸ k.2)⟩
        | .inr j => hh.2 ⟨j, (hS_inr j).mp (((Equiv.symm_apply_eq (joinFin t)).mp hkm).symm ▸ k.2)⟩
      left_inv := fun f ↦ funext fun ⟨k, hk⟩ ↦ by
        dsimp only; split <;> rename_i j hkm <;>
          exact congrArg f (Subtype.ext ((Equiv.symm_apply_eq (joinFin t)).mp hkm).symm)
      right_inv := fun ⟨h₁, h₂⟩ ↦ Prod.ext
        (funext fun j ↦ by
          dsimp only; split <;> rename_i j' hkm
          · rw [Equiv.symm_apply_apply] at hkm; cases hkm; rfl
          · rw [Equiv.symm_apply_apply] at hkm; cases hkm)
        (funext fun j ↦ by
          dsimp only; split <;> rename_i j' hkm
          · rw [Equiv.symm_apply_apply] at hkm; cases hkm
          · rw [Equiv.symm_apply_apply] at hkm; cases hkm; rfl) }
  have hexp : ∀ gA gB : {j : Fin t // I.card ≤ j.1} → V,
      ((⟪kIsoGramVec v I hI gA, kIsoGramVec v I hI gB⟫_ℝ : ℝ) : ℂ) =
      ∑ f : ↥S → W, let h' := fun k ↦ if hk : k ∈ S then f ⟨k, hk⟩ else hDef k
        M.mat (splitLeft (fun k ↦ (mkG gA gB k, h' k)))
          (splitRight (fun k ↦ (mkG gA gB k, h' k))) := fun gA gB ↦ by
    dsimp only [kIsoGramVec]; rw [sum_inner]; simp_rw [inner_sum]
    have hsum_eq :
        ((∑ h₁ : {j : Fin t // I.card ≤ j.1} → W, ∑ h₂ : {j : Fin t // I.card ≤ j.1} → W,
            ⟪v (kIsoPadTuple I hI gA h₁), v (kIsoPadTuple I hI gB h₂)⟫_ℝ : ℝ) : ℂ) =
        ∑ hh : ({j : Fin t // I.card ≤ j.1} → W) × ({j : Fin t // I.card ≤ j.1} → W),
          M.mat (kIsoPadTuple I hI gA hh.1) (kIsoPadTuple I hI gB hh.2) := by
      rw [Fintype.sum_prod_type]; simp_rw [← hv_eq, Complex.ofReal_sum, ← hMR_eq]
    rw [hsum_eq]; refine Fintype.sum_equiv eS.symm _ _ fun hh ↦ ?_
    have hL : kIsoPadTuple I hI gA hh.1 = splitLeft (fun k ↦
        (mkG gA gB k, if hk : k ∈ S then eS.symm hh ⟨k, hk⟩ else hDef k)) := by
      funext j; simp only [splitLeft_eq, kIsoPadTuple]; by_cases hj : j.1 < I.card
      · have hnot : joinFin t (.inl j) ∉ S := fun hm ↦ by have := (hS_inl j).mp hm; omega
        exact Prod.ext (by simp [mkG, gHalf, hj]) (by simp [hj, hnot, hDef, wHalf])
      · have hmem : joinFin t (.inl j) ∈ S := (hS_inl j).mpr (Nat.le_of_not_lt hj)
        have hfst := congrFun (congrArg Prod.fst (eS.apply_symm_apply hh)) ⟨j, Nat.le_of_not_lt hj⟩
        exact Prod.ext (by simp [mkG, gHalf, hj])
          (by simp only [hj, ↓reduceDIte, hmem]; exact hfst.symm)
    have hR : kIsoPadTuple I hI gB hh.2 = splitRight (fun k ↦
        (mkG gA gB k, if hk : k ∈ S then eS.symm hh ⟨k, hk⟩ else hDef k)) := by
      funext j; simp only [splitRight_eq, kIsoPadTuple]; by_cases hj : j.1 < I.card
      · have hnot : joinFin t (.inr j) ∉ S := fun hm ↦ by have := (hS_inr j).mp hm; omega
        exact Prod.ext (by simp [mkG, gHalf, hj]) (by simp [hj, hnot, hDef, wHalf])
      · have hmem : joinFin t (.inr j) ∈ S := (hS_inr j).mpr (Nat.le_of_not_lt hj)
        have hsnd := congrFun (congrArg Prod.snd (eS.apply_symm_apply hh)) ⟨j, Nat.le_of_not_lt hj⟩
        exact Prod.ext (by simp [mkG, gHalf, hj])
          (by simp only [hj, ↓reduceDIte, hmem]; exact hsnd.symm)
    rw [hL, hR]
  have hinner_eq : ∀ ga gb ga' gb' : {j : Fin t // I.card ≤ j.1} → V,
      ⟪kIsoGramVec v I hI ga, kIsoGramVec v I hI gb⟫_ℝ =
        ⟪kIsoGramVec v I hI ga', kIsoGramVec v I hI gb'⟫_ℝ := fun ga gb ga' gb' ↦ by
    apply Complex.ofReal_inj.mp; rw [hexp ga gb, hexp ga' gb']
    refine marginal_sum_W_eq_of_eqOn M S (mkG ga gb) (mkG ga' gb') (fun k hk ↦ ?_) hDef
    have hnot_true : tailPred t I.card k ≠ true := fun ht ↦ hk ((hS_iff k).mpr ht)
    rcases hkm : (joinFin t).symm k with j | j <;>
      · rw [(Equiv.symm_apply_eq (joinFin t)).mp hkm] at hnot_true ⊢
        simp [mkG, gHalf, Nat.lt_of_not_le (by simpa [tailPred] using hnot_true)]
  have hzero : ⟪kIsoGramVec v I hI g₁ - kIsoGramVec v I hI g₂,
      kIsoGramVec v I hI g₁ - kIsoGramVec v I hI g₂⟫_ℝ = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hinner_eq g₁ g₂ g₁ g₁,
      hinner_eq g₂ g₁ g₁ g₁, hinner_eq g₂ g₂ g₁ g₁]; ring
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

private noncomputable def kIsoCanonTuple {V W : Type*} (t : ℕ) (K : Finset (V × W))
    (hK_ne : K.Nonempty) : Fin (2 * t) → V × W :=
  fun r ↦ if hr : r.1 < K.card then (K.equivFin.symm ⟨r.1, hr⟩).1 else hK_ne.choose

private lemma image_kIsoCanonTuple {V W : Type*} [DecidableEq V] [DecidableEq W] {t : ℕ}
    (K : Finset (V × W)) (hK_ne : K.Nonempty) (hK : K.card ≤ 2 * t) :
    Finset.univ.image (kIsoCanonTuple t K hK_ne) = K := by
  ext p; simp only [Finset.mem_image, Finset.mem_univ, true_and, kIsoCanonTuple]; constructor
  · rintro ⟨r, rfl⟩; split_ifs with hr
    · exact (K.equivFin.symm ⟨r.1, hr⟩).2
    · exact hK_ne.choose_spec
  · intro hp; let s := K.equivFin ⟨p, hp⟩; exact ⟨⟨s.1, lt_of_lt_of_le s.isLt hK⟩, by simp [s]⟩

private noncomputable def kIsoLasserreVal {K : ∀ {ι : Type u}, [Fintype ι] → Matrix ι ι ℂ → Prop}
    {t : ℕ} {V W : Type u} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (M : KIsomorphismMatrix K t G H) (I : Finset (V × W)) : ℝ :=
  if hI_ne : I.Nonempty then if I.card ≤ 2 * t then
    (M.mat (splitLeft (kIsoCanonTuple t I hI_ne)) (splitRight (kIsoCanonTuple t I hI_ne))).re
    else 0 else 1

private lemma kIsoLasserreVal_eq_any {K : ∀ {ι : Type u}, [Fintype ι] → Matrix ι ι ℂ → Prop}
    {t : ℕ} (ht : 1 ≤ t) {V W : Type u} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (M : KIsomorphismMatrix K t G H) (I : Finset (V × W))
    (hI_ne : I.Nonempty) (hI : I.card ≤ 2 * t) (z : Fin (2 * t) → V × W)
    (hz : Finset.univ.image z = I) :
    kIsoLasserreVal M I = (M.mat (splitLeft z) (splitRight z)).re := by
  simp only [kIsoLasserreVal, hI_ne, ↓reduceDIte, hI, ↓reduceIte]
  exact congrArg Complex.re
    (same_image_invariant ht M ((image_kIsoCanonTuple I hI_ne hI).trans hz.symm))

private lemma kIsoLasserreVal_eq_inner {t : ℕ} (ht : 1 ≤ t) {V W : Type u}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} (M : KIsomorphismMatrix (fun {_} _ ↦ IsRealSPlus) t G H)
    (v : (Fin t → V × W) → EuclideanSpace ℝ (Fin t → V × W))
    (hv_eq : ∀ u w : Fin t → V × W, (M.mat u w).re = ⟪v u, v w⟫_ℝ)
    (hMR_eq : ∀ u w : Fin t → V × W, M.mat u w = ((M.mat u w).re : ℂ))
    (I J : Finset (V × W)) (hI : I.card ≤ t) (hJ : J.card ≤ t) :
    kIsoLasserreVal M (I ∪ J) = ⟪kIsoGramVec v I hI (fun _ ↦ Classical.arbitrary V),
      kIsoGramVec v J hJ (fun _ ↦ Classical.arbitrary V)⟫_ℝ := by
  by_cases hIJ_ne : (I ∪ J).Nonempty
  · obtain ⟨⟨a₀, b₀⟩, hab₀⟩ := hIJ_ne
    have hIJ_card : (I ∪ J).card ≤ 2 * t := (Finset.card_union_le I J).trans (by omega)
    rw [kIsoGramVec_indep M v hv_eq hMR_eq I hI _ (fun _ ↦ a₀),
      kIsoGramVec_indep M v hv_eq hMR_eq J hJ _ (fun _ ↦ a₀)]
    dsimp only [kIsoGramVec]; rw [sum_inner]; simp_rw [inner_sum]
    let hConstI : {j : Fin t // I.card ≤ j.1} → W := fun _ ↦ b₀
    let hConstJ : {j : Fin t // J.card ≤ j.1} → W := fun _ ↦ b₀
    have hmem_z : ∀ (h₁ : {j : Fin t // I.card ≤ j.1} → W) (h₂ : {j : Fin t // J.card ≤ j.1} → W)
        (p : V × W), p ∈ I ∪ J → ∃ k : Fin (2 * t), concatTuple (kIsoPadTuple I hI (fun _ ↦ a₀) h₁)
          (kIsoPadTuple J hJ (fun _ ↦ a₀) h₂) k = p := fun h₁ h₂ p hp ↦ by
      rcases Finset.mem_union.mp hp with hpI | hpJ
      · let s := I.equivFin ⟨p, hpI⟩
        exact ⟨joinFin t (.inl ⟨s.1, lt_of_lt_of_le s.isLt hI⟩), by simp [kIsoPadTuple, s.isLt, s]⟩
      · let s := J.equivFin ⟨p, hpJ⟩
        exact ⟨joinFin t (.inr ⟨s.1, lt_of_lt_of_le s.isLt hJ⟩), by simp [kIsoPadTuple, s.isLt, s]⟩
    have hterm_zero : ∀ (h₁ : {j : Fin t // I.card ≤ j.1} → W)
        (h₂ : {j : Fin t // J.card ≤ j.1} → W), (h₁ ≠ hConstI ∨ h₂ ≠ hConstJ) →
        ⟪v (kIsoPadTuple I hI (fun _ ↦ a₀) h₁), v (kIsoPadTuple J hJ (fun _ ↦ a₀) h₂)⟫_ℝ = 0 :=
      fun h₁ h₂ hne ↦ by
        rw [← hv_eq]; apply Complex.ofReal_inj.mp; rw [← hMR_eq, Complex.ofReal_zero]
        let z := concatTuple (kIsoPadTuple I hI (fun _ ↦ a₀) h₁) (kIsoPadTuple J hJ (fun _ ↦ a₀) h₂)
        have hzmat : M.mat (kIsoPadTuple I hI (fun _ ↦ a₀) h₁) (kIsoPadTuple J hJ (fun _ ↦ a₀) h₂) =
            M.mat (splitLeft fun k ↦ ((z k).1, (z k).2))
              (splitRight fun k ↦ ((z k).1, (z k).2)) := by
          congr 1 <;> [exact (splitLeft_concatTuple _ _).symm;
            exact (splitRight_concatTuple _ _).symm]
        rw [hzmat]; apply M.support_rel; intro hrel
        obtain ⟨k₀, hk₀⟩ := hmem_z h₁ h₂ (a₀, b₀) hab₀; have hk₀' : z k₀ = (a₀, b₀) := hk₀
        rcases hne with h1ne | h2ne
        · apply h1ne; ext j
          have hk₁ : z (joinFin t (.inl j.1)) = (a₀, h₁ j) := by
            simp [z, kIsoPadTuple, Nat.not_lt.mpr j.2]
          have hfst : (z (joinFin t (.inl j.1))).1 = (z k₀).1 := by rw [hk₁, hk₀']
          simpa [hk₁, hk₀'] using (hrel (joinFin t (.inl j.1)) k₀).1.mp hfst
        · apply h2ne; ext j
          have hk₁ : z (joinFin t (.inr j.1)) = (a₀, h₂ j) := by
            simp [z, kIsoPadTuple, Nat.not_lt.mpr j.2]
          have hfst : (z (joinFin t (.inr j.1))).1 = (z k₀).1 := by rw [hk₁, hk₀']
          simpa [hk₁, hk₀'] using (hrel (joinFin t (.inr j.1)) k₀).1.mp hfst
    rw [Finset.sum_eq_single hConstI]
    · rw [Finset.sum_eq_single hConstJ]
      · rw [← hv_eq]
        let z := concatTuple (kIsoPadTuple I hI (fun _ ↦ a₀) hConstI)
          (kIsoPadTuple J hJ (fun _ ↦ a₀) hConstJ)
        have him : Finset.univ.image z = I ∪ J := by
          ext p; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union]
          refine ⟨?_, fun hp ↦ hmem_z hConstI hConstJ p (Finset.mem_union.mpr hp)⟩
          rintro ⟨k, rfl⟩; rcases hkm : (joinFin t).symm k with j | j <;>
            (rw [(Equiv.symm_apply_eq (joinFin t)).mp hkm]
             simp only [z, concatTuple_inl, concatTuple_inr, kIsoPadTuple]; split_ifs with hj
             · first | exact .inl (I.equivFin.symm ⟨j.1, hj⟩).2
                     | exact .inr (J.equivFin.symm ⟨j.1, hj⟩).2
             · exact Finset.mem_union.mp hab₀)
        exact (kIsoLasserreVal_eq_any ht M (I ∪ J) ⟨(a₀, b₀), hab₀⟩ hIJ_card z him).trans
          (by simp [z])
      · intro h₂ _ h2ne; exact hterm_zero hConstI h₂ (.inr h2ne)
      · simp
    · intro h₁ _ h1ne; exact Finset.sum_eq_zero fun h₂ _ ↦ hterm_zero h₁ h₂ (.inl h1ne)
    · simp
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hIJ_ne
    rcases hIJ_ne with ⟨rfl, rfl⟩
    simp only [Finset.union_self, Finset.not_nonempty_empty, kIsoLasserreVal, ↓reduceDIte]
    let ha₀ : V := Classical.arbitrary V
    dsimp only [kIsoGramVec]; rw [sum_inner]; simp_rw [inner_sum]
    let e : (Fin (2 * t) → W) ≃ ({j : Fin t // (∅ : Finset (V × W)).card ≤ j.1} → W) ×
        ({j : Fin t // (∅ : Finset (V × W)).card ≤ j.1} → W) :=
      ⟨fun h ↦ (fun j ↦ splitLeft h j.1, fun j ↦ splitRight h j.1),
       fun hh ↦ concatTuple (fun i ↦ hh.1 ⟨i, by simp⟩) (fun i ↦ hh.2 ⟨i, by simp⟩),
       fun h ↦ by simp [concatTuple_split],
       fun hh ↦ Prod.ext (funext fun j ↦ by simp only [splitLeft_concatTuple])
         (funext fun j ↦ by simp only [splitRight_concatTuple])⟩
    apply Complex.ofReal_inj.mp; simp only [Complex.ofReal_one, Complex.ofReal_sum]
    simp_rw [← hv_eq, ← hMR_eq]
    rw [(Fintype.sum_prod_type fun hh ↦
      M.mat (kIsoPadTuple ∅ hI (fun _ ↦ ha₀) hh.1) (kIsoPadTuple ∅ hJ (fun _ ↦ ha₀) hh.2)).symm,
      Fintype.sum_equiv e.symm _ _ fun hh ↦ ?_, M.sum_right_eq_one (fun _ ↦ ha₀)]
    have he : ∀ hh, e.symm hh =
        concatTuple (fun i ↦ hh.1 ⟨i, by simp⟩) (fun i ↦ hh.2 ⟨i, by simp⟩) := fun _ ↦ rfl
    exact congrArg₂ M.mat
      (funext fun i ↦ by simp only [kIsoPadTuple, splitLeft_eq]; rw [he]; simp)
      (funext fun i ↦ by simp only [kIsoPadTuple, splitRight_eq]; rw [he]; simp)

private lemma kIsoCanonTuple_update_image {V W : Type*} [DecidableEq V] [DecidableEq W]
    {t : ℕ} (ht : 1 ≤ t) (K : Finset (V × W)) (hK_ne : K.Nonempty) (hK : K.card ≤ 2 * t - 2) :
    let i₀ : Fin (2 * t) := ⟨K.card, by omega⟩; let j₀ : Fin (2 * t) := ⟨2 * t - 1, by omega⟩
    let zBase := kIsoCanonTuple t K hK_ne
    i₀ ≠ j₀ ∧ zBase i₀ = hK_ne.choose ∧ zBase j₀ = hK_ne.choose ∧
      ∀ q : V × W, Finset.univ.image (Function.update zBase i₀ q) = insert q K := by
  dsimp only
  have hij : (⟨K.card, by omega⟩ : Fin (2 * t)) ≠ ⟨2 * t - 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; simp only at this; omega
  have hi : kIsoCanonTuple t K hK_ne ⟨K.card, by omega⟩ = hK_ne.choose := by simp [kIsoCanonTuple]
  have hj : kIsoCanonTuple t K hK_ne ⟨2 * t - 1, by omega⟩ = hK_ne.choose := by
    simp [kIsoCanonTuple, show ¬ 2 * t - 1 < K.card by omega]
  refine ⟨hij, hi, hj, fun q ↦ ?_⟩; have him := image_kIsoCanonTuple (t := t) K hK_ne (by omega)
  ext p; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]; constructor
  · rintro ⟨r, rfl⟩; by_cases hr : r = ⟨K.card, by omega⟩
    · subst hr; exact .inl (by simp)
    · rw [Function.update_of_ne hr]; right
      exact (Finset.ext_iff.mp him _).mp (Finset.mem_image_of_mem _ (Finset.mem_univ r))
  · rintro (rfl | hp)
    · exact ⟨⟨K.card, by omega⟩, by simp⟩
    · by_cases hpa : p = hK_ne.choose
      · subst hpa; exact ⟨⟨2 * t - 1, by omega⟩, by simp [Function.update_of_ne hij.symm, hj]⟩
      · let s := K.equivFin ⟨p, hp⟩; have hrs :
          (⟨s.1, lt_of_lt_of_le s.isLt (by omega)⟩ : Fin (2 * t)) ≠ ⟨K.card, by omega⟩ :=
          fun h ↦ by have := congrArg Fin.val h; simp at this; omega
        exact ⟨⟨s.1, lt_of_lt_of_le s.isLt (by omega)⟩,
          by simp [Function.update_of_ne hrs, kIsoCanonTuple, s.isLt, s]⟩

private lemma kIsoLasserreVal_insert_nonempty_eq {t : ℕ} (ht : 1 ≤ t) {V W : Type u}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (M : KIsomorphismMatrix (fun {_} _ ↦ IsRealSPlus) t G H)
    (hMR_eq : ∀ u w : Fin t → V × W, M.mat u w = ((M.mat u w).re : ℂ))
    {K : Finset (V × W)} (hK : K.card ≤ 2 * t - 2) (q : V × W) (z : Fin (2 * t) → V × W)
    (hz : Finset.univ.image z = insert q K) :
    (kIsoLasserreVal M (insert q K) : ℂ) = M.mat (splitLeft z) (splitRight z) := by
  have := Finset.card_insert_le q K
  rw [kIsoLasserreVal_eq_any ht M (insert q K) ⟨q, Finset.mem_insert_self _ _⟩ (by omega) z hz,
    ← hMR_eq]

private lemma kIsoLasserreVal_empty_sums {t : ℕ} (ht : 1 ≤ t) {V W : Type u}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (M : KIsomorphismMatrix (fun {_} _ ↦ IsRealSPlus) t G H)
    (hMR_eq : ∀ u w : Fin t → V × W, M.mat u w = ((M.mat u w).re : ℂ)) (g : V) (h : W) :
    (∑ w : W, kIsoLasserreVal M (insert (g, w) ∅) = kIsoLasserreVal M ∅) ∧
      (∑ v : V, kIsoLasserreVal M (insert (v, h) ∅) = kIsoLasserreVal M ∅) := by
  rw [show kIsoLasserreVal M ∅ = 1 from by simp [kIsoLasserreVal]]
  have hconst : ∀ {α : Type u} [Fintype α] [DecidableEq α] (F : (Fin (2 * t) → α) → ℂ),
      (∑ f : Fin (2 * t) → α, F f) = 1 →
      (∀ f : Fin (2 * t) → α, f ∉ Finset.univ.image (fun (a : α) (_ : Fin (2 * t)) ↦ a) → F f = 0) →
      (∑ a : α, F fun _ ↦ a) = 1 := fun F h1 hsupp ↦ by
    rwa [← Finset.sum_subset (Finset.subset_univ _) fun f _ hf ↦ hsupp f hf,
      Finset.sum_image fun _ _ _ _ heq ↦ congrFun heq ⟨0, by omega⟩] at h1
  have him : ∀ q : V × W, Finset.univ.image (fun _ : Fin (2 * t) ↦ q) = insert q ∅ := fun q ↦
    Finset.image_const (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) q
  constructor <;>
    · apply Complex.ofReal_inj.mp; rw [Complex.ofReal_sum, Complex.ofReal_one]
      rw [Finset.sum_congr rfl fun x _ ↦
        kIsoLasserreVal_insert_nonempty_eq ht M hMR_eq (by simp) _ _ (him _)]
      first
      | exact hconst _ (M.sum_right_eq_one _) fun f hf ↦ M.support_rel _ _ fun hr ↦
          hf (Finset.mem_image.mpr ⟨f ⟨0, by omega⟩, Finset.mem_univ _,
            funext fun k ↦ (hr ⟨0, by omega⟩ k).1.mp rfl⟩)
      | exact hconst _ (M.sum_left_eq_one _) fun f hf ↦ M.support_rel _ _ fun hr ↦
          hf (Finset.mem_image.mpr ⟨f ⟨0, by omega⟩, Finset.mem_univ _,
            funext fun k ↦ (hr ⟨0, by omega⟩ k).1.mpr rfl⟩)

private lemma kIsoLasserreVal_rowSum {t : ℕ} (ht : 1 ≤ t) {V W : Type u}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} (M : KIsomorphismMatrix (fun {_} _ ↦ IsRealSPlus) t G H)
    (hMR_eq : ∀ u w : Fin t → V × W, M.mat u w = ((M.mat u w).re : ℂ))
    (K : Finset (V × W)) (hK : K.card ≤ 2 * t - 2) (g : V) :
    ∑ h : W, kIsoLasserreVal M (insert (g, h) K) = kIsoLasserreVal M K := by
  by_cases hK_ne : K.Nonempty
  · rcases kIsoCanonTuple_update_image ht K hK_ne hK with ⟨hij₀, hi₀, hj₀, hUpd_im⟩
    let i₀ : Fin (2 * t) := ⟨K.card, by omega⟩; let j₀ : Fin (2 * t) := ⟨2 * t - 1, by omega⟩
    let zBase := kIsoCanonTuple t K hK_ne
    let gBase : Fin (2 * t) → V := fun r ↦ (Function.update zBase i₀ (g, hK_ne.choose.2) r).1
    let hBase : Fin (2 * t) → W := fun r ↦ (zBase r).2
    apply Complex.ofReal_inj.mp; rw [Complex.ofReal_sum]
    simp_rw [fun h ↦ kIsoLasserreVal_insert_nonempty_eq ht M hMR_eq hK (g, h) _ (hUpd_im (g, h))]
    have hEq1 : (∑ h : W, M.mat (splitLeft (Function.update zBase i₀ (g, h)))
        (splitRight (Function.update zBase i₀ (g, h)))) =
        ∑ h : W, M.mat (splitLeft (fun k ↦ (gBase k, Function.update hBase i₀ h k)))
          (splitRight (fun k ↦ (gBase k, Function.update hBase i₀ h k))) :=
      Finset.sum_congr rfl fun h _ ↦ by
        congr 1 <;> congr 1 <;> ext k <;> by_cases hk : k = i₀ <;> simp [gBase, hBase, hk]
    rw [hEq1, ← M.marginal i₀ gBase hBase, Finset.sum_eq_single hK_ne.choose.1]
    · have hEq2 : (fun k ↦ (Function.update gBase i₀ hK_ne.choose.1 k, hBase k)) = zBase :=
        funext fun k ↦ by
          by_cases hk : k = i₀
          · subst hk; exact Prod.ext
              (by simp only [Function.update_self]; exact congrArg Prod.fst hi₀.symm) rfl
          · simp [gBase, hBase, hk]
      rw [hEq2, hMR_eq, ← kIsoLasserreVal_eq_any ht M K hK_ne (by omega) zBase
        (image_kIsoCanonTuple K hK_ne (by omega))]
    · intro v₀ _ hv₀; apply M.support_rel; intro hrel
      have hgv := (hrel i₀ j₀).1.mpr (by
        change (zBase i₀).2 = (zBase j₀).2; dsimp only [zBase, i₀, j₀]; rw [hi₀, hj₀])
      dsimp only [gBase, zBase, j₀] at hgv; rw [Function.update_self,
        Function.update_of_ne hij₀.symm, Function.update_of_ne hij₀.symm, hj₀] at hgv
      exact hv₀ hgv
    · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot
  · rw [Finset.not_nonempty_iff_eq_empty] at hK_ne; subst hK_ne
    exact (kIsoLasserreVal_empty_sums ht M hMR_eq g (Classical.arbitrary W)).1

private lemma kIsoLasserreVal_colSum {t : ℕ} (ht : 1 ≤ t) {V W : Type u}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [Nonempty V]
    {G : SimpleGraph V} {H : SimpleGraph W} (M : KIsomorphismMatrix (fun {_} _ ↦ IsRealSPlus) t G H)
    (hMR_eq : ∀ u w : Fin t → V × W, M.mat u w = ((M.mat u w).re : ℂ))
    (K : Finset (V × W)) (hK : K.card ≤ 2 * t - 2) (h : W) :
    ∑ g : V, kIsoLasserreVal M (insert (g, h) K) = kIsoLasserreVal M K := by
  by_cases hK_ne : K.Nonempty
  · rcases kIsoCanonTuple_update_image ht K hK_ne hK with ⟨hij₀, hi₀, hj₀, hUpd_im⟩
    let i₀ : Fin (2 * t) := ⟨K.card, by omega⟩; let j₀ : Fin (2 * t) := ⟨2 * t - 1, by omega⟩
    let zBase := kIsoCanonTuple t K hK_ne
    let gBase : Fin (2 * t) → V := fun r ↦ (zBase r).1
    let hBase : Fin (2 * t) → W := fun r ↦ (Function.update zBase i₀ (hK_ne.choose.1, h) r).2
    apply Complex.ofReal_inj.mp; rw [Complex.ofReal_sum]
    simp_rw [fun g ↦ kIsoLasserreVal_insert_nonempty_eq ht M hMR_eq hK (g, h) _ (hUpd_im (g, h))]
    have hEq1 : (∑ g : V, M.mat (splitLeft (Function.update zBase i₀ (g, h)))
        (splitRight (Function.update zBase i₀ (g, h)))) =
        ∑ g : V, M.mat (splitLeft (fun k ↦ (Function.update gBase i₀ g k, hBase k)))
          (splitRight (fun k ↦ (Function.update gBase i₀ g k, hBase k))) :=
      Finset.sum_congr rfl fun g _ ↦ by
        congr 1 <;> congr 1 <;> ext k <;> by_cases hk : k = i₀ <;> simp [gBase, hBase, hk]
    rw [hEq1, M.marginal i₀ gBase hBase, Finset.sum_eq_single hK_ne.choose.2]
    · have hEq2 : (fun k ↦ (gBase k, Function.update hBase i₀ hK_ne.choose.2 k)) = zBase :=
        funext fun k ↦ by
          by_cases hk : k = i₀
          · subst hk; exact Prod.ext rfl
              (by simp only [Function.update_self]; exact congrArg Prod.snd hi₀.symm)
          · simp [gBase, hBase, hk]
      rw [hEq2, hMR_eq, ← kIsoLasserreVal_eq_any ht M K hK_ne (by omega) zBase
        (image_kIsoCanonTuple K hK_ne (by omega))]
    · intro w₀ _ hw₀; apply M.support_rel; intro hrel
      have hhw := (hrel i₀ j₀).1.mp (by
        change (zBase i₀).1 = (zBase j₀).1; dsimp only [zBase, i₀, j₀]; rw [hi₀, hj₀])
      dsimp only [hBase, zBase, j₀] at hhw; rw [Function.update_self,
        Function.update_of_ne hij₀.symm, Function.update_of_ne hij₀.symm, hj₀] at hhw
      exact hw₀ hhw
    · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot
  · rw [Finset.not_nonempty_iff_eq_empty] at hK_ne; subst hK_ne
    exact (kIsoLasserreVal_empty_sums ht M hMR_eq (Classical.arbitrary V) h).2

private lemma kIsomorphismMatrix_to_lasserreSol {t : ℕ} (ht : 1 ≤ t) {V W : Type u}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (M : KIsomorphismMatrix (fun {_} _ ↦ IsRealSPlus) t G H) :
    ∃ y : LasserreSol t G H,
      (∀ u v, 0 ≤ (M.mat u v).re) → ∀ I : Finset (V × W), I.card ≤ 2 * t → 0 ≤ y.val I := by
  have hMR_eq : ∀ u v, M.mat u v = ((M.mat u v).re : ℂ) :=
    fun u v ↦ Complex.ext rfl (by simpa using M.mem_K.2 u v)
  obtain ⟨v, hv⟩ := exists_gram_vectors (posSemidef_re_of_isRealSPlus M.mem_K)
  have hv_eq : ∀ u w : Fin t → V × W, (M.mat u w).re = ⟪v u, v w⟫_ℝ := fun u w ↦ (hv u w).symm
  let y : LasserreSol t G H :=
    { val := kIsoLasserreVal M
      psd := by
        let w : {I : Finset (V × W) // I.card ≤ t} → EuclideanSpace ℝ (Fin t → V × W) :=
          fun I ↦ kIsoGramVec v I.1 I.2 (fun _ ↦ Classical.arbitrary V)
        have hmat : (Matrix.of fun I J : {I : Finset (V × W) // I.card ≤ t} ↦
            kIsoLasserreVal M (I.1 ∪ J.1)) = Matrix.gram ℝ w := by
          ext I J; exact kIsoLasserreVal_eq_inner ht M v hv_eq hMR_eq I.1 J.1 I.2 J.2
        rw [hmat]; exact posSemidef_gram_direct w
      rowSum := fun K hK g ↦ kIsoLasserreVal_rowSum ht M hMR_eq K hK g
      colSum := fun K hK h ↦ kIsoLasserreVal_colSum ht M hMR_eq K hK h
      partialIso := fun K hK hnot ↦ by
        by_cases hK_ne : K.Nonempty
        · simp only [kIsoLasserreVal, hK_ne, ↓reduceDIte, hK, ↓reduceIte]
          apply Complex.ofReal_inj.mp; rw [← hMR_eq, Complex.ofReal_zero]
          refine M.support_rel _ _ fun hrel ↦ hnot ?_
          rw [← image_kIsoCanonTuple K hK_ne hK]
          exact (isPartialIso_image_eq_iff_sameRelType G H
            (fun k ↦ (kIsoCanonTuple t K hK_ne k).1)
            (fun k ↦ (kIsoCanonTuple t K hK_ne k).2)).mpr hrel
        · exfalso; rw [Finset.not_nonempty_iff_eq_empty] at hK_ne; subst hK_ne
          exact hnot (fun p hp ↦ False.elim (Finset.notMem_empty p hp))
      empty_eq_one := by simp [kIsoLasserreVal] }
  refine ⟨y, fun hnn I hI ↦ ?_⟩
  by_cases hI_ne : I.Nonempty
  · simp only [y, kIsoLasserreVal, hI_ne, ↓reduceDIte, hI, ↓reduceIte]; exact hnn _ _
  · rw [Finset.not_nonempty_iff_eq_empty] at hI_ne; subst hI_ne; simp [y, kIsoLasserreVal]

private lemma lasserre_kIso_bridge {t : ℕ} (ht : 1 ≤ t) {V W : Type u}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (∀ y : LasserreSol t G H, ∃ M : KIsomorphismMatrix (fun {_} _ ↦ IsRealSPlus) t G H,
      (∀ I, I.card ≤ 2 * t → 0 ≤ y.val I) → ∀ u₁ u₂, 0 ≤ (M.mat u₁ u₂).re) ∧
    (∀ M : KIsomorphismMatrix (fun {_} _ ↦ IsRealSPlus) t G H, ∃ y : LasserreSol t G H,
      (∀ u v, 0 ≤ (M.mat u v).re) → ∀ I, I.card ≤ 2 * t → 0 ≤ y.val I) := by
  refine ⟨fun y ↦ ?_, fun M ↦ ?_⟩
  · by_cases hV : Nonempty V
    · obtain ⟨M, hM⟩ := lasserreSol_to_kIsomorphismMatrix ht y
      exact ⟨M, fun hy u₁ u₂ ↦ hM u₁ u₂ ▸ hy _ ((Finset.card_union_le _ _).trans
        (by simpa [two_mul] using add_le_add (card_pairSet_le u₁) (card_pairSet_le u₂)))⟩
    · have : IsEmpty V := not_nonempty_iff.mp hV
      have : IsEmpty W := not_nonempty_iff.mp fun h ↦ hV ((lasserreSol_nonempty_iff y).mpr h)
      let M := kIsomorphismMatrix_of_isEmpty ht G H
      exact ⟨⟨M.mat, ⟨M.mem_K.1, fun i j ↦ (M.mem_K.2 i j).1⟩, M.marginal, M.sum_right_eq_one,
        M.sum_left_eq_one, M.support_rel, M.perm_symm⟩,
        fun _ _ _ ↦ by simp [M, kIsomorphismMatrix_of_isEmpty]⟩
  · by_cases hV : Nonempty V
    · have : Nonempty W := Fintype.card_pos_iff.mp (M.card_eq_card ht ▸ Fintype.card_pos)
      exact kIsomorphismMatrix_to_lasserreSol ht M
    · have : IsEmpty V := not_nonempty_iff.mp hV
      have : IsEmpty W := Fintype.card_eq_zero_iff.mp (M.card_eq_card ht ▸ Fintype.card_eq_zero)
      exact ⟨lasserreSol_of_isEmpty G H, fun _ _ _ ↦ zero_le_one⟩

/-- Section 3.3 (`thm:lasserre-s+-iso`): level-`t` Lasserre feasibility (`t ≥ 1`) is
equivalent to level-`t` real $\mathcal{S}_+$-isomorphism. -/
theorem lasserreEquiv_iff_kIsomorphic_realSPlus {t : ℕ} (ht : 1 ≤ t) {V W : Type u}
    [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    LasserreEquiv t G H ↔ KIsomorphic (fun {_} _ ↦ IsRealSPlus) t G H := by
  let _ : Fintype V := Fintype.ofFinite V; let _ : Fintype W := Fintype.ofFinite W
  let _ : DecidableEq V := Classical.decEq V; let _ : DecidableEq W := Classical.decEq W
  rw [lasserreEquiv_def, kIsomorphic_def]
  exact ⟨fun ⟨y⟩ ↦ let ⟨M, _⟩ := (lasserre_kIso_bridge ht G H).1 y; ⟨M⟩,
    fun ⟨M⟩ ↦ let ⟨y, _⟩ := (lasserre_kIso_bridge ht G H).2 M; ⟨y⟩⟩

/-- Theorem `thm:lasserre-s+-iso`: level-`t` Lasserre feasibility (`t ≥ 1`) is equivalent to
level-`t` $\mathcal{S}_+$-isomorphism. -/
theorem lasserreEquiv_iff_kIsomorphic_sPlus {t : ℕ} (ht : 1 ≤ t) {V W : Type u}
    [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    LasserreEquiv t G H ↔ KIsomorphic (fun {_} _ ↦ IsSPlus) t G H :=
  (lasserreEquiv_iff_kIsomorphic_realSPlus ht G H).trans
    (kIsomorphic_sPlus_iff_realSPlus t G H).symm

/-- Theorem `thm:lasserre-dnn-iso`: level-`t` Lasserre feasibility with non-negativity constraints
(`t ≥ 1`) is equivalent to level-`t` $\mathcal{DNN}$-isomorphism. -/
theorem lasserrePlusEquiv_iff_kIsomorphic_dnn {t : ℕ} (ht : 1 ≤ t) {V W : Type u}
    [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    LasserrePlusEquiv t G H ↔ KIsomorphic (fun {_} _ ↦ IsDNN) t G H := by
  let _ : Fintype V := Fintype.ofFinite V; let _ : Fintype W := Fintype.ofFinite W
  let _ : DecidableEq V := Classical.decEq V; let _ : DecidableEq W := Classical.decEq W
  rw [lasserrePlusEquiv_def, kIsomorphic_def]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨M⟩ ↦ ?_⟩
  · obtain ⟨M, hnn⟩ := (lasserre_kIso_bridge ht G H).1 y
    exact ⟨⟨M.mat, ⟨M.mem_K.1, fun u₁ u₂ ↦ ⟨M.mem_K.2 u₁ u₂, hnn hy u₁ u₂⟩⟩,
      M.marginal, M.sum_right_eq_one, M.sum_left_eq_one, M.support_rel, M.perm_symm⟩⟩
  · obtain ⟨y, hnn⟩ := (lasserre_kIso_bridge ht G H).2
      ⟨M.mat, ⟨M.mem_K.1, fun u v ↦ (M.mem_K.2 u v).1⟩, M.marginal, M.sum_right_eq_one,
        M.sum_left_eq_one, M.support_rel, M.perm_symm⟩
    exact ⟨y, hnn fun u v ↦ (M.mem_K.2 u v).2⟩

end LasserreKIsomorphicEquiv

end Papers.arxiv_2302_10538
