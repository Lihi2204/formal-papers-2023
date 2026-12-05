module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasmin Aguillon, Eric Burkholder, Xingyu
   Cheng, Spencer Eddins, Emma Harrell, Kenji Kozai, Elijah Leake, Pedro Morales, "Linking
   number of monotonic cycles in random book embeddings of complete graphs", arXiv:2301.02082,
   https://arxiv.org/abs/2301.02082v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02082.EulerianAscents
public import Papers.arxiv_2301_02082.InteriorEdges
public import Papers.arxiv_2301_02082.CycleEnumeration
public import Papers.arxiv_2301_02082.MeanSquaredLinking
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Eulerian Linking-Number Distribution of Monotonic Cycles

This module formalizes Section 4 Theorem 5, Corollary 6, Table 2, and Corollary 8 of
`arXiv:2301.02082`.

## Main declarations

- `linkingNumber_eq_zero_of_interiorEdgeCount_one`,
  `card_perm_linkingNumber_eq_of_isMonotonic`, `prob_linkingNumber_eq_of_isMonotonic`,
  `prob_linkingNumber_eq_of_isStrictlyIncreasing`: exact distribution of linking numbers for
  disjoint monotonic and strictly increasing cycles in random book embeddings.
- `overallLinkingProb`, `overallLinkingProb_eq`, `sum_sq_mul_overallLinkingProb_eq`: overall
  linking-number distribution across all pairs of disjoint monotonic $n$-cycles in $K_{2n}$ and
  agreement of its second moment with `totalMeanSquaredLinking`.

## Source correspondence

- Section 4, Theorem 5 (, `rev4.tex` lines 368–467):
  `prob_linkingNumber_eq_of_isStrictlyIncreasing`.
- Section 4, Corollary 6 (, `rev4.tex` lines 575–583)
  and $i = 1$ boundary case: `card_perm_linkingNumber_eq_of_isMonotonic`,
  `prob_linkingNumber_eq_of_isMonotonic`, and `linkingNumber_eq_zero_of_interiorEdgeCount_one`.
- Section 4, Table 2 (, `rev4.tex`
  lines 596–616): `eulerianLinkingCount_row_one` through `eulerianLinkingCount_row_four`.
- Section 4, Corollary 8 (, `rev4.tex` lines 708–714):
  `overallLinkingProb`, `overallLinkingProb_eq`, and `sum_sq_mul_overallLinkingProb_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_02082

attribute [local instance] instFintypeInteriorEdge

/-! ### Induced sub-permutations and interlaced interior edges -/

section InducedPermutations

private noncomputable def inducedPerm {N k : ℕ} (e : Fin k ↪ InteriorEdge N)
    (σ : Equiv.Perm (InteriorEdge N)) : Equiv.Perm (Fin k) :=
  let g : Fin k → Fin (Fintype.card (InteriorEdge N)) := fun j ↦ edgeHeight σ (e j)
  have hg : Function.Injective g := (edgeHeight_injective σ).comp e.injective
  let f : Fin k → Finset.univ.image g :=
    fun j ↦ ⟨g j, Finset.mem_image_of_mem g (Finset.mem_univ j)⟩
  have hf : Function.Bijective f :=
    ⟨fun _ _ h ↦ hg (Subtype.ext_iff.mp h),
     fun ⟨_, hy⟩ ↦ by rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩; exact ⟨j, rfl⟩⟩
  have hcard : (Finset.univ.image g).card = k := by
    rw [Finset.card_image_of_injective _ hg, Finset.card_fin]
  (Equiv.ofBijective f hf).trans ((Finset.orderIsoOfFin _ hcard).toEquiv.symm)

private lemma ofBijective_trans_orderIso_symm_lt_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α → β) (hf : Function.Bijective f) (iso : α ≃o β) (a₁ a₂ : α) :
    ((Equiv.ofBijective f hf).trans iso.toEquiv.symm) a₁ <
      ((Equiv.ofBijective f hf).trans iso.toEquiv.symm) a₂ ↔ f a₁ < f a₂ := by
  rw [← iso.lt_iff_lt]
  simp

private lemma inducedPerm_lt_iff {N k : ℕ} (e : Fin k ↪ InteriorEdge N)
    (σ : Equiv.Perm (InteriorEdge N)) (j₁ j₂ : Fin k) :
    inducedPerm e σ j₁ < inducedPerm e σ j₂ ↔ edgeHeight σ (e j₁) < edgeHeight σ (e j₂) :=
  (ofBijective_trans_orderIso_symm_lt_iff _ _ _ j₁ j₂).trans Subtype.mk_lt_mk

private lemma perm_eq_of_lt_iff {k : ℕ} {τ₁ τ₂ : Equiv.Perm (Fin k)}
    (h : ∀ i j : Fin k, τ₁ i < τ₁ j ↔ τ₂ i < τ₂ j) : τ₁ = τ₂ := by
  ext j
  have hcard : ∀ τ : Equiv.Perm (Fin k),
      (Finset.univ.filter fun i : Fin k ↦ τ i < τ j).card = (τ j).val := by
    intro τ
    have hbij : (Finset.univ.filter fun i : Fin k ↦ τ i < τ j).card = (Finset.Iio (τ j)).card :=
      Finset.card_bij (fun i _ ↦ τ i)
        (fun _ hi ↦ Finset.mem_Iio.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ heq ↦ τ.injective heq)
        (fun y hy ↦ ⟨τ.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa using Finset.mem_Iio.mp hy⟩, τ.apply_symm_apply y⟩)
    rw [hbij, Fin.card_Iio]
  have h1 := hcard τ₁; have h2 := hcard τ₂
  have hfilt : (Finset.univ.filter fun i : Fin k ↦ τ₁ i < τ₁ j) =
      (Finset.univ.filter fun i : Fin k ↦ τ₂ i < τ₂ j) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, h]
  rw [hfilt] at h1; omega

private lemma inducedPerm_mul_viaEmbedding {N k : ℕ} (e : Fin k ↪ InteriorEdge N)
    (σ : Equiv.Perm (InteriorEdge N)) (α : Equiv.Perm (Fin k)) :
    inducedPerm e (σ * α.viaEmbedding e) = inducedPerm e σ * α := by
  refine perm_eq_of_lt_iff fun j₁ j₂ ↦ ?_
  rw [inducedPerm_lt_iff, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, inducedPerm_lt_iff]
  convert Iff.rfl using 2
  · exact congrArg (edgeHeight σ) (Equiv.Perm.viaEmbedding_apply α e j₁).symm
  · exact congrArg (edgeHeight σ) (Equiv.Perm.viaEmbedding_apply α e j₂).symm

private lemma card_filter_inducedPerm {N k : ℕ} (e : Fin k ↪ InteriorEdge N)
    (P : Equiv.Perm (Fin k) → Prop) [DecidablePred P] :
    (Finset.univ.filter fun σ : Equiv.Perm (InteriorEdge N) ↦ P (inducedPerm e σ)).card *
        k.factorial =
      Fintype.card (Equiv.Perm (InteriorEdge N)) * (Finset.univ.filter P).card := by
  classical
  have hbij :
      ((Finset.univ.filter fun σ : Equiv.Perm (InteriorEdge N) ↦ P (inducedPerm e σ)) ×ˢ
        (Finset.univ : Finset (Equiv.Perm (Fin k)))).card =
      (Finset.univ.filter fun p : Equiv.Perm (InteriorEdge N) × Equiv.Perm (Fin k) ↦
        P (inducedPerm e p.1 * p.2)).card := by
    refine Finset.card_bij
      (fun (p : Equiv.Perm (InteriorEdge N) × Equiv.Perm (Fin k)) _ ↦
        (p.1 * (p.2.viaEmbedding e)⁻¹, p.2)) ?_ ?_ ?_
    · intro ⟨σ, α⟩ hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, and_true, true_and] at hp ⊢
      have hmul := inducedPerm_mul_viaEmbedding e (σ * (α.viaEmbedding e)⁻¹) α
      rw [mul_assoc, inv_mul_cancel, mul_one] at hmul; rwa [← hmul]
    · intro ⟨_, _⟩ _ ⟨_, _⟩ _ h; obtain ⟨h1, rfl⟩ := Prod.mk.inj h
      exact Prod.ext (mul_right_cancel h1) rfl
    · intro ⟨σ, α⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨(σ * α.viaEmbedding e, α), ?_, by ext <;> simp⟩
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, and_true, true_and,
        inducedPerm_mul_viaEmbedding]
      exact hp
  rw [Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hbij
  rw [hbij, Finset.card_filter, Fintype.sum_prod_type]
  have hconst : ∀ σ : Equiv.Perm (InteriorEdge N),
      (∑ α : Equiv.Perm (Fin k), if P (inducedPerm e σ * α) then (1 : ℕ) else 0) =
        (Finset.univ.filter P).card := by
    intro σ; rw [← Finset.card_filter]
    refine Finset.card_bij (fun (α : Equiv.Perm (Fin k)) _ ↦ inducedPerm e σ * α)
      (fun α hα ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hα).2⟩)
      (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun τ hτ ↦ ⟨(inducedPerm e σ)⁻¹ * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← mul_assoc, mul_inv_cancel, one_mul]; exact (Finset.mem_filter.mp hτ).2⟩, by
        rw [← mul_assoc, mul_inv_cancel, one_mul]⟩)
  simp_rw [hconst]; rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

end InducedPermutations

/-! ### Alternating interior-edge cycle for disjoint strictly increasing cycles -/

section AlternatingInteriorEdges

private def cycShiftEquiv {k : ℕ} (hk : 1 ≤ k) (s : Fin k) : Fin k ≃ Fin k where
  toFun r := cycShift k s r.val
  invFun q := ⟨(q.val + k - s.val) % k, Nat.mod_lt _ (by omega)⟩
  left_inv r := by
    have hdist := cycDist_cycShift s r.val
    rw [cycDist_def, Nat.mod_eq_of_lt r.isLt] at hdist; exact Fin.ext hdist
  right_inv q := by
    have hsh := cycShift_cycDist s q; rw [cycDist_def] at hsh; exact hsh

private def shiftCycle {N k : ℕ} (C : OrientedCycle N k) (s : Fin k) : OrientedCycle N k where
  verts := fun r ↦ C.verts (cycShiftEquiv (by have := C.three_le; omega) s r)
  three_le := C.three_le
  injective := C.injective.comp (cycShiftEquiv (by have := C.three_le; omega) s).injective

private lemma shiftCycle_dirEdge {N k : ℕ} (C : OrientedCycle N k) (s r : Fin k) :
    (shiftCycle C s).dirEdge r =
      C.dirEdge (cycShiftEquiv (by have := C.three_le; omega) s r) := by
  have hnext : cycShift k s (cycNext k r).val = cycNext k (cycShift k s r.val) := by
    apply Fin.ext; rw [cycShift_def, cycNext_def, cycNext_def, cycShift_def]; dsimp only
    rw [Nat.add_mod s.val ((r.val + 1) % k), Nat.mod_mod, ← Nat.add_mod, ← Nat.add_assoc]
    exact (Nat.mod_add_mod (s.val + r.val) k 1).symm
  rw [OrientedCycle.dirEdge_def, OrientedCycle.dirEdge_def]
  dsimp only [shiftCycle, cycShiftEquiv, Equiv.coe_fn_mk]; rw [hnext]

private lemma range_shiftCycle {N k : ℕ} (C : OrientedCycle N k) (s : Fin k) :
    Set.range (shiftCycle C s).verts = Set.range C.verts := by
  ext x; simp only [Set.mem_range, shiftCycle]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨_, hr⟩, fun ⟨r, hr⟩ ↦
    ⟨(cycShiftEquiv (by have := C.three_le; omega) s).symm r,
      by rw [Equiv.apply_symm_apply]; exact hr⟩⟩

private lemma interiorEdgeCount_shiftCycle {N k : ℕ} (C : OrientedCycle N k) (s : Fin k) :
    (shiftCycle C s).interiorEdgeCount = C.interiorEdgeCount := by
  classical
  rw [OrientedCycle.interiorEdgeCount_eq_card_filter,
    OrientedCycle.interiorEdgeCount_eq_card_filter]
  let e := cycShiftEquiv (by have := C.three_le; omega) s
  refine Finset.card_bij (fun (r : Fin k) _ ↦ e r)
    (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have h := (Finset.mem_filter.mp hr).2; rwa [shiftCycle_dirEdge] at h⟩)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun q hq ↦ ⟨e.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [shiftCycle_dirEdge, e.apply_symm_apply]; exact (Finset.mem_filter.mp hq).2⟩,
      e.apply_symm_apply q⟩)

private lemma crossingSum_shiftCycle_left {N m n : ℕ} (σ : Equiv.Perm (InteriorEdge N))
    (P : OrientedCycle N m) (Q : OrientedCycle N n) (s : Fin m) :
    crossingSum σ (shiftCycle P s) Q = crossingSum σ P Q := by
  rw [crossingSum_def, crossingSum_def]; simp_rw [shiftCycle_dirEdge]
  exact (cycShiftEquiv (by have := P.three_le; omega) s).sum_comp
    (fun r : Fin m ↦ ∑ q : Fin n,
      dirCrossingSign σ (P.dirEdge r).1 (P.dirEdge r).2 (Q.dirEdge q).1 (Q.dirEdge q).2)

private lemma crossingSum_shiftCycle_right {N m n : ℕ} (σ : Equiv.Perm (InteriorEdge N))
    (P : OrientedCycle N m) (Q : OrientedCycle N n) (s : Fin n) :
    crossingSum σ P (shiftCycle Q s) = crossingSum σ P Q := by
  rw [crossingSum_def, crossingSum_def]; simp_rw [shiftCycle_dirEdge]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  exact (cycShiftEquiv (by have := Q.three_le; omega) s).sum_comp
    (fun q : Fin n ↦
      dirCrossingSign σ (P.dirEdge r).1 (P.dirEdge r).2 (Q.dirEdge q).1 (Q.dirEdge q).2)

private lemma exists_shiftCycle_strictMono {N k : ℕ} {C : OrientedCycle N k}
    (hinc : C.IsStrictlyIncreasing) : ∃ s : Fin k, StrictMono (shiftCycle C s).verts := by
  rcases hinc with ⟨s, hs⟩
  refine ⟨s, fun r₁ r₂ hlt ↦ ?_⟩
  have hk := C.three_le
  have hstep : ∀ a b : ℕ, a < b → b < k →
      C.verts (cycShift k s a) < C.verts (cycShift k s b) := by
    intro a b hab hb
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases heq : a = b
      · subst heq; exact hs ⟨a, by omega⟩
      · exact lt_trans (ih (by omega) (by omega)) (hs ⟨b, by omega⟩)
  exact hstep r₁.val r₂.val hlt r₂.isLt

private lemma strictMono_isStrictlyIncreasing {N k : ℕ} {C : OrientedCycle N k}
    (hmono : StrictMono C.verts) : C.IsStrictlyIncreasing := by
  have hk := C.three_le
  refine ⟨⟨0, by omega⟩, fun r ↦ ?_⟩
  have hr1 : r.val + 1 < k := by have := r.isLt; omega
  have h0 : ∀ (j : ℕ) (hj : j < k), cycShift k ⟨0, by omega⟩ j = ⟨j, hj⟩ := by
    intro j hj; apply Fin.ext; rw [cycShift_def]; dsimp only; rw [zero_add, Nat.mod_eq_of_lt hj]
  rw [h0 r.val (by omega), h0 (r.val + 1) hr1]
  exact hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r.val))

private lemma inOpenArc_dirEdge_of_lt {N m : ℕ} {P : OrientedCycle N m}
    (hmono : StrictMono P.verts) {r : Fin m} (hr : r.val + 1 < m) (x : Fin N) :
    InOpenArc N (P.dirEdge r).1 (P.dirEdge r).2 x ↔
      (P.verts r).val < x.val ∧ x.val < (P.verts ⟨r.val + 1, hr⟩).val := by
  have hnext : cycNext m r = ⟨r.val + 1, hr⟩ := by
    apply Fin.ext; rw [cycNext_def]; exact Nat.mod_eq_of_lt hr
  rw [inOpenArc_iff, OrientedCycle.dirEdge_fst, OrientedCycle.dirEdge_snd, hnext,
    cycDist_def, cycDist_def]
  have hlt_uv : (P.verts r).val < (P.verts ⟨r.val + 1, hr⟩).val :=
    hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r.val))
  have hv_lt := (P.verts ⟨r.val + 1, hr⟩).isLt; have hx_lt := x.isLt
  have hdist_uv : ((P.verts ⟨r.val + 1, hr⟩).val + N - (P.verts r).val) % N =
      (P.verts ⟨r.val + 1, hr⟩).val - (P.verts r).val := by
    have e1 : (P.verts ⟨r.val + 1, hr⟩).val + N - (P.verts r).val =
        ((P.verts ⟨r.val + 1, hr⟩).val - (P.verts r).val) + N := by omega
    rw [e1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hdist_uv]
  by_cases hrx : (P.verts r).val ≤ x.val
  · have e1 : x.val + N - (P.verts r).val = (x.val - (P.verts r).val) + N := by omega
    rw [e1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

private lemma inOpenArc_dirEdge_of_last {N m : ℕ} {P : OrientedCycle N m}
    (hmono : StrictMono P.verts) {r : Fin m} (hr : r.val + 1 = m) (x : Fin N) :
    InOpenArc N (P.dirEdge r).1 (P.dirEdge r).2 x ↔
      (P.verts r).val < x.val ∨ x.val < (P.verts ⟨0, by have := P.three_le; omega⟩).val := by
  have hm := P.three_le
  have hnext : cycNext m r = ⟨0, by omega⟩ := by
    apply Fin.ext; rw [cycNext_def]; dsimp only; rw [hr, Nat.mod_self]
  rw [inOpenArc_iff, OrientedCycle.dirEdge_fst, OrientedCycle.dirEdge_snd, hnext,
    cycDist_def, cycDist_def]
  have hlt_0r : (P.verts ⟨0, by omega⟩).val < (P.verts r).val :=
    hmono (Fin.mk_lt_mk.mpr (by omega))
  have hr_lt := (P.verts r).isLt; have hx_lt := x.isLt
  have hdist_uv : ((P.verts ⟨0, by omega⟩).val + N - (P.verts r).val) % N =
      (P.verts ⟨0, by omega⟩).val + N - (P.verts r).val := Nat.mod_eq_of_lt (by omega)
  rw [hdist_uv]
  by_cases hrx : (P.verts r).val ≤ x.val
  · have e1 : x.val + N - (P.verts r).val = (x.val - (P.verts r).val) + N := by omega
    rw [e1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

private lemma inOpenArc_dirEdge_disjoint {N m : ℕ} {P : OrientedCycle N m}
    (hmono : StrictMono P.verts) {r₁ r₂ : Fin m} (hne : r₁ ≠ r₂) (x : Fin N) :
    ¬ (InOpenArc N (P.dirEdge r₁).1 (P.dirEdge r₁).2 x ∧
       InOpenArc N (P.dirEdge r₂).1 (P.dirEdge r₂).2 x) := by
  suffices h : ∀ a b : Fin m, a < b →
      ¬ (InOpenArc N (P.dirEdge a).1 (P.dirEdge a).2 x ∧
         InOpenArc N (P.dirEdge b).1 (P.dirEdge b).2 x) by
    rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · exact h r₁ r₂ hlt
    · exact absurd rfl hne
    · exact fun ⟨h1, h2⟩ ↦ h r₂ r₁ hgt ⟨h2, h1⟩
  intro a b hab ⟨ha, hb⟩
  have ha_lt : a.val + 1 < m := by have := b.isLt; omega
  rw [inOpenArc_dirEdge_of_lt hmono ha_lt] at ha
  have hle_ab : (P.verts ⟨a.val + 1, ha_lt⟩).val ≤ (P.verts b).val := by
    by_cases heq : a.val + 1 = b.val
    · have : (⟨a.val + 1, ha_lt⟩ : Fin m) = b := Fin.ext heq; rw [this]
    · exact le_of_lt (hmono (Fin.mk_lt_mk.mpr (by omega)))
  by_cases hb_last : b.val + 1 = m
  · rw [inOpenArc_dirEdge_of_last hmono hb_last] at hb
    have h0_le_a : (P.verts ⟨0, by have := P.three_le; omega⟩).val ≤ (P.verts a).val := by
      by_cases ha0 : a.val = 0
      · have : (⟨0, by have := P.three_le; omega⟩ : Fin m) = a := Fin.ext ha0.symm; rw [this]
      · exact le_of_lt (hmono (Fin.mk_lt_mk.mpr (by omega)))
    omega
  · rw [inOpenArc_dirEdge_of_lt hmono (by have := b.isLt; omega)] at hb; omega

private lemma exists_inOpenArc_dirEdge {N m : ℕ} {P : OrientedCycle N m}
    (hmono : StrictMono P.verts) {y : Fin N} (hy : y ∉ Set.range P.verts) :
    ∃ r : Fin m, InOpenArc N (P.dirEdge r).1 (P.dirEdge r).2 y := by
  have hm := P.three_le
  let r₀ : Fin m := ⟨0, by omega⟩
  let rlast : Fin m := ⟨m - 1, by omega⟩
  have hlast_eq : rlast.val + 1 = m := by dsimp [rlast]; omega
  by_cases hout : (P.verts rlast).val < y.val ∨ y.val < (P.verts r₀).val
  · exact ⟨rlast, (inOpenArc_dirEdge_of_last hmono hlast_eq y).mpr hout⟩
  · have hy0 : (P.verts r₀).val < y.val := by
      have : (P.verts r₀).val ≠ y.val := fun h ↦ hy ⟨r₀, Fin.ext h⟩; omega
    have hylast : y.val < (P.verts rlast).val := by
      have : (P.verts rlast).val ≠ y.val := fun h ↦ hy ⟨rlast, Fin.ext h⟩; omega
    let S := Finset.univ.filter fun r : Fin m ↦ (P.verts r).val < y.val
    have hSne : S.Nonempty := ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy0⟩⟩
    let r := S.max' hSne
    have hr_lt_y : (P.verts r).val < y.val := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
    have hr_succ_lt : r.val + 1 < m := by
      have := r.isLt
      have : r.val ≠ m - 1 := fun hv ↦ by
        have heq : r = rlast := Fin.ext hv; rw [heq] at hr_lt_y; omega
      omega
    have hy_lt_succ : y.val < (P.verts ⟨r.val + 1, hr_succ_lt⟩).val := by
      by_contra hle
      have hlt_succ : (P.verts ⟨r.val + 1, hr_succ_lt⟩).val < y.val := by
        have : (P.verts ⟨r.val + 1, hr_succ_lt⟩).val ≠ y.val :=
          fun h ↦ hy ⟨⟨r.val + 1, hr_succ_lt⟩, Fin.ext h⟩
        omega
      have hle_max : r.val + 1 ≤ r.val := Finset.le_max' S ⟨r.val + 1, hr_succ_lt⟩
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_succ⟩)
      omega
    exact ⟨r, (inOpenArc_dirEdge_of_lt hmono hr_succ_lt y).mpr ⟨hr_lt_y, hy_lt_succ⟩⟩

private lemma isInteriorEdge_of_inOpenArc {N : ℕ} {u v y : Fin N}
    (h4 : 4 ≤ N) (hback : 2 ≤ cycDist N v u) (harc : InOpenArc N u v y) :
    IsInteriorEdge N u v := by
  rw [inOpenArc_iff] at harc
  have huv : u ≠ v := fun h ↦ by rw [h, cycDist_self] at harc; omega
  have hsum := cycDist_add_symm huv
  rw [isInteriorEdge_iff_two_le_cycDist (by omega) huv]; omega

private lemma dirCrossingSign_eq_zero_of_not_crosses {N : ℕ} (σ : Equiv.Perm (InteriorEdge N))
    (u v w z : Fin N) (hnc : ¬ (CrossesPosDir N u v w z ∨ CrossesNegDir N u v w z)) :
    dirCrossingSign σ u v w z = 0 := by
  by_cases h1 : IsInteriorEdge N u v
  · by_cases h2 : IsInteriorEdge N w z
    · exact (dite_eq_left h1).trans ((dite_eq_left h2).trans
        ((ite_eq_right fun h ↦ hnc (Or.inl h)).trans (ite_eq_right fun h ↦ hnc (Or.inr h))))
    · exact (dite_eq_left h1).trans (dite_eq_right h2)
  · exact dite_eq_right h1

private lemma dirCrossingSign_of_crossesPosDir {N : ℕ} (σ : Equiv.Perm (InteriorEdge N))
    {u v w z : Fin N} (h1 : IsInteriorEdge N u v) (h2 : IsInteriorEdge N w z)
    (hp : CrossesPosDir N u v w z) :
    dirCrossingSign σ u v w z =
      if edgeHeight σ (dirToInteriorEdge h2) < edgeHeight σ (dirToInteriorEdge h1)
      then -1 else 1 :=
  (dite_eq_left h1).trans ((dite_eq_left h2).trans (ite_eq_left hp))

private lemma dirCrossingSign_of_crossesNegDir {N : ℕ} (σ : Equiv.Perm (InteriorEdge N))
    {u v w z : Fin N} (h1 : IsInteriorEdge N u v) (h2 : IsInteriorEdge N w z)
    (hn : CrossesNegDir N u v w z) :
    dirCrossingSign σ u v w z =
      if edgeHeight σ (dirToInteriorEdge h1) < edgeHeight σ (dirToInteriorEdge h2)
      then -1 else 1 :=
  (dite_eq_left h1).trans ((dite_eq_left h2).trans
    ((ite_eq_right fun h ↦ not_crossesPosDir_and_crossesNegDir ⟨h, hn⟩).trans (ite_eq_left hn)))

private lemma crossesPosDir_and_negDir_of_arcs {N : ℕ} {u₁ v₁ u₂ v₂ x y : Fin N}
    (hx : InOpenArc N u₁ v₁ x) (hy : InOpenArc N u₂ v₂ y)
    (hx_not2 : ¬ InOpenArc N u₂ v₂ x) (hy_not1 : ¬ InOpenArc N u₁ v₁ y)
    (hy_ne_u1 : y ≠ u₁) (hy_ne_v1 : y ≠ v₁) (hx_ne_u2 : x ≠ u₂) (hx_ne_v2 : x ≠ v₂) :
    CrossesPosDir N u₁ v₁ x y ∧ CrossesNegDir N u₂ v₂ x y := by
  rw [inOpenArc_iff] at hx hy hx_not2 hy_not1
  have hy_pos1 : 0 < cycDist N u₁ y := cycDist_pos_iff.mpr hy_ne_u1.symm
  have hy_ne1 : cycDist N u₁ y ≠ cycDist N u₁ v₁ := fun h ↦
    hy_ne_v1 (cycDist_eq_zero_iff.mp (by rw [cycDist_sub_of_le (le_of_eq h), h, Nat.sub_self]))
  have hx_pos2 : 0 < cycDist N u₂ x := cycDist_pos_iff.mpr hx_ne_u2.symm
  have hx_ne2 : cycDist N u₂ x ≠ cycDist N u₂ v₂ := fun h ↦
    hx_ne_v2 (cycDist_eq_zero_iff.mp (by rw [cycDist_sub_of_le (le_of_eq h), h, Nat.sub_self]))
  exact ⟨⟨hx.1, hx.2, by omega⟩, ⟨hy.1, hy.2, by omega⟩⟩

private lemma cycDist_step_strictMono {N k : ℕ} {C : OrientedCycle N k}
    (hmono : StrictMono C.verts) (s₀ : Fin k) {j : ℕ} (hj : j + 1 < k) :
    cycDist N (C.verts s₀) (C.verts (cycShift k s₀ j)) <
      cycDist N (C.verts s₀) (C.verts (cycShift k s₀ (j + 1))) := by
  have hk : 0 < k := Fin.pos s₀
  have hinc := strictMono_isStrictlyIncreasing hmono
  have hne : cycShift k s₀ (j + 1) ≠ s₀ := fun h ↦ by
    have hd := cycDist_cycShift s₀ (j + 1)
    rw [h, cycDist_self, Nat.mod_eq_of_lt hj] at hd; omega
  have hpos : 0 < cycDist N (C.verts s₀) (C.verts (cycShift k s₀ (j + 1))) :=
    cycDist_pos_iff.mpr (C.injective.ne hne.symm)
  by_contra hle; push Not at hle
  have hne_j : cycShift k s₀ j ≠ s₀ := fun h ↦ by rw [h, cycDist_self] at hle; omega
  have hsub := cycDist_sub_of_le (u := C.verts s₀) (w := C.verts (cycShift k s₀ (j + 1)))
    (x := C.verts (cycShift k s₀ j)) hle
  have hne_step : cycShift k s₀ j ≠ cycShift k s₀ (j + 1) := fun h ↦ by
    have hd1 := cycDist_cycShift s₀ j; have hd2 := cycDist_cycShift s₀ (j + 1)
    rw [h, hd2, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt (by omega)] at hd1; omega
  have hsum := cycDist_add_symm (C.injective.ne hne_step)
  have hsum_j := cycDist_add_symm (C.injective.ne hne_j)
  have hltN := cycDist_lt (C.verts s₀) (C.verts (cycShift k s₀ j))
  have hnot := not_mem_openArc_of_isStrictlyIncreasing hinc (cycShift k s₀ j) s₀
  rw [← cycShift_succ] at hnot; exact hnot ⟨by omega, by omega⟩

private lemma cycDist_ordered_of_strictMono {N m : ℕ} {P : OrientedCycle N m}
    (hmono : StrictMono P.verts) {r₀ r₁ r₂ : Fin m}
    (hd01 : 0 < cycDist m r₀ r₁) (hd12 : cycDist m r₀ r₁ < cycDist m r₀ r₂)
    {x₀ x₁ x₂ : Fin N}
    (hx₀ : InOpenArc N (P.dirEdge r₀).1 (P.dirEdge r₀).2 x₀)
    (hx₁ : InOpenArc N (P.dirEdge r₁).1 (P.dirEdge r₁).2 x₁)
    (hx₂ : InOpenArc N (P.dirEdge r₂).1 (P.dirEdge r₂).2 x₂) :
    InOpenArc N x₀ x₂ x₁ := by
  have hstep_mono : ∀ a b : ℕ, a ≤ b → b < m →
      cycDist N (P.verts r₀) (P.verts (cycShift m r₀ a)) ≤
        cycDist N (P.verts r₀) (P.verts (cycShift m r₀ b)) := by
    intro a b hab hb; induction b with
    | zero => simp [show a = 0 by omega]
    | succ b ih =>
      by_cases heq : a = b + 1
      · rw [heq]
      · exact le_trans (ih (by omega) (by omega))
          (le_of_lt (cycDist_step_strictMono hmono r₀ (by omega)))
  have hlow : ∀ r : Fin m, r ≠ r₀ → ∀ y : Fin N,
      InOpenArc N (P.dirEdge r).1 (P.dirEdge r).2 y →
      cycDist N (P.verts r₀) (P.verts r) < cycDist N (P.verts r₀) y := by
    intro r hr y hy
    have hr0_not := not_mem_openArc_of_isStrictlyIncreasing
      (strictMono_isStrictlyIncreasing hmono) r r₀
    rw [inOpenArc_iff, OrientedCycle.dirEdge_fst, OrientedCycle.dirEdge_snd] at hy
    have hru_pos : 0 < cycDist N (P.verts r₀) (P.verts r) :=
      cycDist_pos_iff.mpr (P.injective.ne hr.symm)
    have hr0_pos : 0 < cycDist N (P.verts r) (P.verts r₀) :=
      cycDist_pos_iff.mpr (P.injective.ne hr)
    have hlt_next_N := cycDist_lt (P.verts r) (P.verts (cycNext m r))
    have hy_ne0 : y ≠ P.verts r₀ := fun h ↦ by
      rw [h] at hy; have := cycDist_add_symm (P.injective.ne hr); omega
    have hy0_pos : 0 < cycDist N (P.verts r₀) y := cycDist_pos_iff.mpr hy_ne0.symm
    by_cases hle : cycDist N (P.verts r₀) (P.verts r) ≤ cycDist N (P.verts r₀) y
    · exact lt_of_le_of_ne hle fun h ↦ by
        have hsub := cycDist_sub_of_le (u := P.verts r₀) (w := P.verts r) (x := y) hle
        rw [h, Nat.sub_self] at hsub; omega
    · exfalso
      have hsub_yu := cycDist_sub_of_le (u := P.verts r₀) (w := y) (x := P.verts r) (by omega)
      have hry_ne : P.verts r ≠ y := fun h ↦ by rw [h, cycDist_self] at hy; omega
      have hsum_ry := cycDist_add_symm hry_ne
      have hsum_r0 := cycDist_add_symm (P.injective.ne hr)
      exact hr0_not ⟨hr0_pos, by omega⟩
  have hr1_ne : r₁ ≠ r₀ := (cycDist_pos_iff.mp hd01).symm
  have hr2_ne : r₂ ≠ r₀ := (cycDist_pos_iff.mp (lt_trans hd01 hd12)).symm
  have hd2_lt : cycDist m r₀ r₂ < m := cycDist_lt r₀ r₂
  have hlow1 := hlow r₁ hr1_ne x₁ hx₁
  have hup1 : cycDist N (P.verts r₀) x₁ <
      cycDist N (P.verts r₀) (P.verts (cycNext m r₁)) := by
    rw [inOpenArc_iff, OrientedCycle.dirEdge_fst, OrientedCycle.dirEdge_snd] at hx₁
    have hst := cycDist_step_strictMono hmono r₀ (j := cycDist m r₀ r₁) (by omega)
    rw [cycShift_cycDist, cycShift_succ, cycShift_cycDist] at hst
    have hsub_uv := cycDist_sub_of_le (le_of_lt hst)
    have hsub_ux := cycDist_sub_of_le (le_of_lt hlow1); omega
  have hlow2 := hlow r₂ hr2_ne x₂ hx₂
  rw [inOpenArc_iff, OrientedCycle.dirEdge_fst, OrientedCycle.dirEdge_snd] at hx₀
  have h1_le_r1 : cycDist N (P.verts r₀) (P.verts (cycNext m r₀)) ≤
      cycDist N (P.verts r₀) (P.verts r₁) := by
    have hnext0 : cycNext m r₀ = cycShift m r₀ 1 := by
      rw [← zero_add 1, cycShift_succ, cycShift_zero]
    rw [hnext0, ← cycShift_cycDist r₀ r₁]
    exact hstep_mono 1 (cycDist m r₀ r₁) (by omega) (cycDist_lt r₀ r₁)
  have hr1next_le_r2 : cycDist N (P.verts r₀) (P.verts (cycNext m r₁)) ≤
      cycDist N (P.verts r₀) (P.verts r₂) := by
    have hr1n : cycShift m r₀ (cycDist m r₀ r₁ + 1) = cycNext m r₁ := by
      rw [cycShift_succ, cycShift_cycDist]
    rw [← hr1n, ← cycShift_cycDist r₀ r₂]
    exact hstep_mono (cycDist m r₀ r₁ + 1) (cycDist m r₀ r₂) (by omega) hd2_lt
  rw [inOpenArc_iff]
  have hd01_N : cycDist N (P.verts r₀) x₀ < cycDist N (P.verts r₀) x₁ := by omega
  have hd12_N : cycDist N (P.verts r₀) x₁ < cycDist N (P.verts r₀) x₂ := by omega
  have hs01 := cycDist_sub_of_le (le_of_lt hd01_N)
  have hs02 := cycDist_sub_of_le (le_of_lt (lt_trans hd01_N hd12_N)); omega

private lemma strictMono_cycDist_lt_of_lt {i m : ℕ} (hi : 2 ≤ i) {idxP : Fin i → Fin m}
    (hidxP_mono : StrictMono idxP) (a b : Fin i) (hba : b ≠ a) (hbnext : b ≠ cycNext i a) :
    0 < cycDist m (idxP a) (idxP (cycNext i a)) ∧
      cycDist m (idxP a) (idxP (cycNext i a)) < cycDist m (idxP a) (idxP b) := by
  have hne_next : cycNext i a ≠ a := fun h ↦ by
    have := cycDist_cycNext hi a; rw [h, cycDist_self] at this; omega
  refine ⟨cycDist_pos_iff.mpr (hidxP_mono.injective.ne hne_next.symm), ?_⟩
  rw [cycDist_def, cycDist_def]
  have ha_lt := (idxP a).isLt; have hnext_lt := (idxP (cycNext i a)).isLt
  have hb_lt := (idxP b).isLt
  by_cases ha_last : a.val + 1 = i
  · have hnext0 : cycNext i a = ⟨0, by omega⟩ := by
      apply Fin.ext; rw [cycNext_def]; dsimp only; rw [ha_last, Nat.mod_self]
    rw [hnext0]
    have h0_lt_b : (idxP ⟨0, by omega⟩).val < (idxP b).val :=
      hidxP_mono (Fin.mk_lt_mk.mpr (by
        have : b.val ≠ 0 := fun hv ↦ hbnext (by rw [hnext0]; exact Fin.ext hv); omega))
    have hb_lt_a : (idxP b).val < (idxP a).val :=
      hidxP_mono (Fin.mk_lt_mk.mpr (by
        have : b.val ≠ a.val := fun hv ↦ hba (Fin.ext hv); have := b.isLt; omega))
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · have hnext_eq : cycNext i a = ⟨a.val + 1, by have := a.isLt; omega⟩ := by
      apply Fin.ext; rw [cycNext_def]; exact Nat.mod_eq_of_lt (by have := a.isLt; omega)
    have ha_lt_next : (idxP a).val < (idxP (cycNext i a)).val :=
      hidxP_mono (by rw [hnext_eq]; exact Fin.mk_lt_mk.mpr (Nat.lt_succ_self a.val))
    have h1 : ((idxP (cycNext i a)).val + m - (idxP a).val) % m =
        (idxP (cycNext i a)).val - (idxP a).val := by
      have e1 : (idxP (cycNext i a)).val + m - (idxP a).val =
          ((idxP (cycNext i a)).val - (idxP a).val) + m := by omega
      rw [e1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    by_cases hab_lt : a.val < b.val
    · have hnext_lt_b : (idxP (cycNext i a)).val < (idxP b).val :=
        hidxP_mono (by
          rw [hnext_eq]
          have : b.val ≠ a.val + 1 := fun hv ↦ hbnext (by rw [hnext_eq]; exact Fin.ext hv)
          exact Fin.mk_lt_mk.mpr (by omega))
      have h2 : ((idxP b).val + m - (idxP a).val) % m = (idxP b).val - (idxP a).val := by
        have e2 : (idxP b).val + m - (idxP a).val = ((idxP b).val - (idxP a).val) + m := by omega
        rw [e2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h2]; omega
    · have hb_lt_a : (idxP b).val < (idxP a).val :=
        hidxP_mono (Fin.mk_lt_mk.mpr (by
          have : b.val ≠ a.val := fun hv ↦ hba (Fin.ext hv); omega))
      rw [Nat.mod_eq_of_lt (by omega)]; omega

private lemma dirEdge_sym2_injective {N k : ℕ} (C : OrientedCycle N k) {r₁ r₂ : Fin k}
    (h : s((C.dirEdge r₁).1, (C.dirEdge r₁).2) = s((C.dirEdge r₂).1, (C.dirEdge r₂).2)) :
    r₁ = r₂ := by
  have hk := C.three_le; rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact C.injective h1
  · exfalso
    have hd1 := cycDist_cycNext (by omega : 2 ≤ k) r₁
    have hd2 := cycDist_cycNext (by omega : 2 ≤ k) r₂
    have h1' : r₁ = cycNext k r₂ := C.injective h1
    have h2' : cycNext k r₁ = r₂ := C.injective h2
    have hne : cycNext k r₂ ≠ r₂ := fun heq ↦ by rw [heq, cycDist_self] at hd2; omega
    have hsum := cycDist_add_symm hne
    rw [h2', h1'] at hd1; omega

private lemma ite_height_lt_flip {N : ℕ} (σ : Equiv.Perm (InteriorEdge N))
    {e₁ e₂ : InteriorEdge N} (hne : e₁ ≠ e₂) :
    (if edgeHeight σ e₂ < edgeHeight σ e₁ then (-1 : ℤ) else 1) =
      if edgeHeight σ e₁ < edgeHeight σ e₂ then 1 else -1 := by
  have hne' : edgeHeight σ e₁ ≠ edgeHeight σ e₂ := (edgeHeight_injective σ).ne hne
  by_cases h12 : edgeHeight σ e₁ < edgeHeight σ e₂
  · rw [ite_eq_right (not_lt.mpr (le_of_lt h12)), ite_eq_left h12]
  · have h21 : edgeHeight σ e₂ < edgeHeight σ e₁ := lt_of_le_of_ne (not_lt.mp h12) hne'.symm
    rw [ite_eq_left h21, ite_eq_right h12]

private lemma exists_alternatingInteriorEdges {m n : ℕ}
    {P : OrientedCycle (m + n) m} {Q : OrientedCycle (m + n) n}
    (hdisj : DisjointCycles P Q)
    (hP : StrictMono P.verts) (hQ : StrictMono Q.verts)
    (hi : 2 ≤ P.interiorEdgeCount) :
    ∃ (e : Fin (2 * P.interiorEdgeCount) ↪ InteriorEdge (m + n)),
      ∀ (σ : Equiv.Perm (InteriorEdge (m + n))),
        crossingSum σ P Q =
          ∑ j : Fin (2 * P.interiorEdgeCount),
            if edgeHeight σ (e j) < edgeHeight σ (e (cycNext (2 * P.interiorEdgeCount) j))
            then (1 : ℤ) else -1 := by
  classical
  have hm := P.three_le; have hn := Q.three_le
  have hP_inc := strictMono_isStrictlyIncreasing hP
  have hQ_inc := strictMono_isStrictlyIncreasing hQ
  let IP : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦
    IsInteriorEdge (m + n) (P.dirEdge r).1 (P.dirEdge r).2
  have hIP : IP.card = P.interiorEdgeCount := P.interiorEdgeCount_eq_card_filter.symm
  let i := P.interiorEdgeCount
  let idxP : Fin i → Fin m := fun a ↦ (IP.orderIsoOfFin hIP a).1
  have hidxP_mono : StrictMono idxP := fun _ _ hab ↦ (IP.orderIsoOfFin hIP).lt_iff_lt.mpr hab
  have hidxP_mem : ∀ a : Fin i,
      IsInteriorEdge (m + n) (P.dirEdge (idxP a)).1 (P.dirEdge (idxP a)).2 :=
    fun a ↦ (Finset.mem_filter.mp (IP.orderIsoOfFin hIP a).2).2
  have hidxP_surj : ∀ r : Fin m, IsInteriorEdge (m + n) (P.dirEdge r).1 (P.dirEdge r).2 →
      ∃ a : Fin i, idxP a = r := by
    intro r hr; let x : IP := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
    exact ⟨(IP.orderIsoOfFin hIP).symm x,
      congrArg Subtype.val ((IP.orderIsoOfFin hIP).apply_symm_apply x)⟩
  have hQ_arc : ∀ s : Fin n, ∃! a : Fin i,
      InOpenArc (m + n) (P.dirEdge (idxP a)).1 (P.dirEdge (idxP a)).2 (Q.verts s) := by
    intro s
    obtain ⟨r, hr⟩ := exists_inOpenArc_dirEdge hP (fun h ↦ Set.disjoint_right.mp hdisj ⟨s, rfl⟩ h)
    have hback : 2 ≤ cycDist (m + n) (P.dirEdge r).2 (P.dirEdge r).1 := by
      let r2 := cycNext m (cycNext m r)
      have hne_r2_r : r2 ≠ r := fun h ↦ by
        have hd1 := cycDist_cycNext (by omega : 2 ≤ m) r
        have hd2 := cycDist_cycNext (by omega : 2 ≤ m) (cycNext m r)
        dsimp only [r2] at h; rw [h] at hd2
        have hne_r : r ≠ cycNext m r := fun h0 ↦ by rw [← h0, cycDist_self] at hd1; omega
        have hsum := cycDist_add_symm hne_r; omega
      have hne_r2_next : r2 ≠ cycNext m r := fun h ↦ by
        have hd := cycDist_cycNext (by omega : 2 ≤ m) (cycNext m r)
        dsimp only [r2] at h; rw [h, cycDist_self] at hd; omega
      have hnot := not_mem_openArc_of_isStrictlyIncreasing hP_inc r r2
      have hw_ne1 : P.verts r2 ≠ (P.dirEdge r).1 := P.injective.ne hne_r2_r
      have hw_ne2 : P.verts r2 ≠ (P.dirEdge r).2 := P.injective.ne hne_r2_next
      have hw_pos1 : 0 < cycDist (m + n) (P.dirEdge r).1 (P.verts r2) :=
        cycDist_pos_iff.mpr hw_ne1.symm
      have hw_pos1' : 0 < cycDist (m + n) (P.verts r2) (P.verts r) :=
        cycDist_pos_iff.mpr hw_ne1
      have hw_pos2 : 0 < cycDist (m + n) (P.dirEdge r).2 (P.verts r2) :=
        cycDist_pos_iff.mpr hw_ne2.symm
      have hsum_uv := cycDist_add_symm (P.dirEdge_ne r)
      have hsum_uw := cycDist_add_symm hw_ne1
      have hsum_vw := cycDist_add_symm hw_ne2
      simp only [OrientedCycle.dirEdge_fst, OrientedCycle.dirEdge_snd]
        at hw_pos1 hw_pos2 hsum_uv hsum_uw hsum_vw hnot ⊢
      have hsub := cycDist_sub_of_le (u := P.verts r)
        (w := P.verts (cycNext m r)) (x := P.verts r2) (by omega)
      omega
    obtain ⟨a, rfl⟩ := hidxP_surj r (isInteriorEdge_of_inOpenArc (by omega) hback hr)
    refine ⟨a, hr, fun b hb ↦ by_contra fun hba ↦
      inOpenArc_dirEdge_disjoint hP (hidxP_mono.injective.ne hba) (Q.verts s) ⟨hb, hr⟩⟩
  choose arcIdx harcIdx_spec harcIdx_uniq using hQ_arc
  have harcIdx_surj : Function.Surjective arcIdx := by
    intro a
    let x₁ := cycNext (m + n) (P.dirEdge (idxP a)).1
    have hdist_uv := (isInteriorEdge_iff_two_le_cycDist (by omega) (hidxP_mem a).1).mp (hidxP_mem a)
    have hx₁_arc : InOpenArc (m + n) (P.dirEdge (idxP a)).1 (P.dirEdge (idxP a)).2 x₁ := by
      rw [inOpenArc_iff]; dsimp only [x₁]; rw [cycDist_cycNext (by omega)]; omega
    have hx₁_notP : x₁ ∉ Set.range P.verts := by
      rintro ⟨q, hq⟩
      rw [← hq, inOpenArc_iff, OrientedCycle.dirEdge_fst, OrientedCycle.dirEdge_snd] at hx₁_arc
      exact not_mem_openArc_of_isStrictlyIncreasing hP_inc (idxP a) q hx₁_arc
    have hx₁_inQ : x₁ ∈ Set.range Q.verts := by
      by_contra hx₁_notQ
      have hcard_le : ((Finset.univ.image P.verts) ∪ (Finset.univ.image Q.verts)).card ≤
          ((Finset.univ : Finset (Fin (m + n))).erase x₁).card :=
        Finset.card_le_card fun y hy ↦ Finset.mem_erase.mpr
          ⟨fun hyx ↦ by
            subst hyx; rcases Finset.mem_union.mp hy with hp | hq
            · rcases Finset.mem_image.mp hp with ⟨r, _, hr⟩; exact hx₁_notP ⟨r, hr⟩
            · rcases Finset.mem_image.mp hq with ⟨s, _, hs⟩; exact hx₁_notQ ⟨s, hs⟩,
           Finset.mem_univ y⟩
      have hdisj_img : Disjoint (Finset.univ.image P.verts) (Finset.univ.image Q.verts) := by
        rw [Finset.disjoint_left]; intro y hy1 hy2
        rcases Finset.mem_image.mp hy1 with ⟨rp, _, rfl⟩
        rcases Finset.mem_image.mp hy2 with ⟨rq, _, hq⟩
        exact Set.disjoint_left.mp hdisj ⟨rp, rfl⟩ ⟨rq, hq⟩
      rw [Finset.card_union_of_disjoint hdisj_img, Finset.card_image_of_injective _ P.injective,
        Finset.card_image_of_injective _ Q.injective, Finset.card_fin, Finset.card_fin,
        Finset.card_erase_of_mem (Finset.mem_univ x₁), Finset.card_univ, Fintype.card_fin]
        at hcard_le
      omega
    rcases hx₁_inQ with ⟨s, hs⟩; exact ⟨s, (harcIdx_uniq s a (hs ▸ hx₁_arc)).symm⟩
  have harcIdx_step : ∀ s : Fin n,
      arcIdx (cycNext n s) = arcIdx s ∨ arcIdx (cycNext n s) = cycNext i (arcIdx s) := by
    intro s; by_contra hnot; push Not at hnot
    obtain ⟨s', hs'⟩ := harcIdx_surj (cycNext i (arcIdx s))
    have hd := strictMono_cycDist_lt_of_lt hi hidxP_mono (arcIdx s) (arcIdx (cycNext n s))
      hnot.1 hnot.2
    have hspec' : InOpenArc (m + n) (P.dirEdge (idxP (cycNext i (arcIdx s)))).1
        (P.dirEdge (idxP (cycNext i (arcIdx s)))).2 (Q.verts s') := by
      have h0 := harcIdx_spec s'; rwa [hs'] at h0
    have hopen := cycDist_ordered_of_strictMono hP hd.1 hd.2
      (harcIdx_spec s) hspec' (harcIdx_spec (cycNext n s))
    rw [inOpenArc_iff] at hopen
    exact not_mem_openArc_of_isStrictlyIncreasing hQ_inc s s' hopen
  have hex_idxQ : ∀ a : Fin i,
      ∃ s : Fin n, arcIdx s = a ∧ arcIdx (cycNext n s) = cycNext i a := by
    intro a; obtain ⟨s₀, hs₀⟩ := harcIdx_surj a; obtain ⟨s₁, hs₁⟩ := harcIdx_surj (cycNext i a)
    have hne_next : cycNext i a ≠ a := fun h ↦ by
      have := cycDist_cycNext hi a; rw [h, cycDist_self] at this; omega
    let d := cycDist n s₀ s₁
    have hd_ne : arcIdx (cycShift n s₀ d) ≠ a := by rw [cycShift_cycDist, hs₁]; exact hne_next
    have hex_k : ∃ k : ℕ, k ≤ d ∧ arcIdx (cycShift n s₀ k) ≠ a := ⟨d, le_rfl, hd_ne⟩
    let k₀ := Nat.find hex_k
    have hk₀_spec : k₀ ≤ d ∧ arcIdx (cycShift n s₀ k₀) ≠ a := Nat.find_spec hex_k
    have hk₀_pos : 1 ≤ k₀ := by
      by_contra h0; have hk0 : k₀ = 0 := by omega
      exact hk₀_spec.2 (by rw [hk0, cycShift_zero, hs₀])
    let s := cycShift n s₀ (k₀ - 1)
    have hs_eq : arcIdx s = a := by
      by_contra hne; have := Nat.find_min' hex_k ⟨by omega, hne⟩; omega
    have hnext_s : cycNext n s = cycShift n s₀ k₀ := by
      dsimp only [s]; rw [← cycShift_succ]; congr 1; omega
    refine ⟨s, hs_eq, ?_⟩
    rcases harcIdx_step s with h1 | h2
    · exfalso; rw [hnext_s, hs_eq] at h1; exact hk₀_spec.2 h1
    · rwa [hs_eq] at h2
  choose idxQ hidxQ_cur hidxQ_next using hex_idxQ
  have hcross_both : ∀ a : Fin i,
      CrossesPosDir (m + n) (P.dirEdge (idxP a)).1 (P.dirEdge (idxP a)).2
        (Q.dirEdge (idxQ a)).1 (Q.dirEdge (idxQ a)).2 ∧
      CrossesNegDir (m + n) (P.dirEdge (idxP (cycNext i a))).1 (P.dirEdge (idxP (cycNext i a))).2
        (Q.dirEdge (idxQ a)).1 (Q.dirEdge (idxQ a)).2 := by
    intro a
    have hne_next : cycNext i a ≠ a := fun h ↦ by
      have := cycDist_cycNext hi a; rw [h, cycDist_self] at this; omega
    have hx := harcIdx_spec (idxQ a); rw [hidxQ_cur a] at hx
    have hy := harcIdx_spec (cycNext n (idxQ a)); rw [hidxQ_next a] at hy
    refine crossesPosDir_and_negDir_of_arcs hx hy
      (fun h ↦ hne_next (by
        have := harcIdx_uniq (idxQ a) (cycNext i a) h; rwa [hidxQ_cur a] at this))
      (fun h ↦ hne_next.symm (by
        have := harcIdx_uniq (cycNext n (idxQ a)) a h; rwa [hidxQ_next a] at this))
      (fun h ↦ Set.disjoint_right.mp hdisj ⟨cycNext n (idxQ a), rfl⟩ ⟨idxP a, h.symm⟩)
      (fun h ↦ Set.disjoint_right.mp hdisj ⟨cycNext n (idxQ a), rfl⟩ ⟨cycNext m (idxP a), h.symm⟩)
      (fun h ↦ Set.disjoint_right.mp hdisj ⟨idxQ a, rfl⟩ ⟨idxP (cycNext i a), h.symm⟩)
      (fun h ↦ Set.disjoint_right.mp hdisj
        ⟨idxQ a, rfl⟩ ⟨cycNext m (idxP (cycNext i a)), h.symm⟩)
  have hidxQ_int : ∀ a : Fin i,
      IsInteriorEdge (m + n) (Q.dirEdge (idxQ a)).1 (Q.dirEdge (idxQ a)).2 := by
    intro a; by_contra hnot
    have hext : IsExteriorEdge (m + n) (Q.dirEdge (idxQ a)).1 (Q.dirEdge (idxQ a)).2 := by
      have hne := Q.dirEdge_ne (idxQ a); rw [isInteriorEdge_iff] at hnot; grind
    exact not_crossesPosDir_of_isExteriorEdge_right hext (hcross_both a).1
  have hidxQ_inj : Function.Injective idxQ := by
    intro a₁ a₂ h; have h1 := hidxQ_cur a₁; rw [h, hidxQ_cur a₂] at h1; exact h1.symm
  let eFun : Fin (2 * i) → InteriorEdge (m + n) := fun j ↦
    if hj : Even j.val then
      dirToInteriorEdge (hidxP_mem ⟨j.val / 2, by have := j.isLt; omega⟩)
    else
      dirToInteriorEdge (hidxQ_int ⟨j.val / 2, by have := j.isLt; omega⟩)
  have heFun_even : ∀ (a : ℕ) (ha : a < i),
      eFun ⟨2 * a, by omega⟩ = dirToInteriorEdge (hidxP_mem ⟨a, ha⟩) := by
    intro a ha; dsimp only [eFun]; rw [dite_eq_left ⟨a, by omega⟩]
    have hdiv : (⟨(2 * a) / 2, by omega⟩ : Fin i) = ⟨a, ha⟩ := Fin.ext (by simp)
    rw [hdiv]
  have heFun_odd : ∀ (a : ℕ) (ha : a < i),
      eFun ⟨2 * a + 1, by omega⟩ = dirToInteriorEdge (hidxQ_int ⟨a, ha⟩) := by
    intro a ha; dsimp only [eFun]; rw [dite_eq_right (by simp)]
    have hdiv : (⟨(2 * a + 1) / 2, by omega⟩ : Fin i) = ⟨a, ha⟩ := Fin.ext (by dsimp only; omega)
    rw [hdiv]
  have heFun_inj : Function.Injective eFun := by
    intro j₁ j₂ h
    have hval : (eFun j₁).1 = (eFun j₂).1 := congrArg Subtype.val h
    by_cases he1 : Even j₁.val <;> by_cases he2 : Even j₂.val
    · dsimp only [eFun] at hval; rw [dite_eq_left he1, dite_eq_left he2] at hval
      have hdiv : j₁.val / 2 = j₂.val / 2 :=
        congrArg Fin.val (hidxP_mono.injective (dirEdge_sym2_injective P hval))
      rcases he1 with ⟨_, _⟩; rcases he2 with ⟨_, _⟩; exact Fin.ext (by omega)
    · exfalso; dsimp only [eFun] at hval; rw [dite_eq_left he1, dite_eq_right he2] at hval
      change s((P.dirEdge _).1, (P.dirEdge _).2) = s((Q.dirEdge _).1, (Q.dirEdge _).2) at hval
      rw [Sym2.eq_iff] at hval
      rcases hval with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact Set.disjoint_left.mp hdisj ⟨_, rfl⟩ ⟨_, h1.symm⟩
    · exfalso; dsimp only [eFun] at hval; rw [dite_eq_right he1, dite_eq_left he2] at hval
      change s((Q.dirEdge _).1, (Q.dirEdge _).2) = s((P.dirEdge _).1, (P.dirEdge _).2) at hval
      rw [Sym2.eq_iff] at hval
      rcases hval with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact Set.disjoint_right.mp hdisj ⟨_, rfl⟩ ⟨_, h1.symm⟩
    · dsimp only [eFun] at hval; rw [dite_eq_right he1, dite_eq_right he2] at hval
      have hdiv : j₁.val / 2 = j₂.val / 2 :=
        congrArg Fin.val (hidxQ_inj (dirEdge_sym2_injective Q hval))
      have ho1 := Nat.not_even_iff_odd.mp he1; have ho2 := Nat.not_even_iff_odd.mp he2
      rcases ho1 with ⟨_, _⟩; rcases ho2 with ⟨_, _⟩; exact Fin.ext (by omega)
  refine ⟨⟨eFun, heFun_inj⟩, fun σ ↦ ?_⟩
  let crossSet : Finset (Fin m × Fin n) := Finset.univ.filter fun p : Fin m × Fin n ↦
    CrossesPosDir (m + n) (P.dirEdge p.1).1 (P.dirEdge p.1).2
      (Q.dirEdge p.2).1 (Q.dirEdge p.2).2 ∨
    CrossesNegDir (m + n) (P.dirEdge p.1).1 (P.dirEdge p.1).2
      (Q.dirEdge p.2).1 (Q.dirEdge p.2).2
  let pairMap : Fin (2 * i) → Fin m × Fin n := fun j ↦
    if Even j.val then
      (idxP ⟨j.val / 2, by have := j.isLt; omega⟩, idxQ ⟨j.val / 2, by have := j.isLt; omega⟩)
    else
      (idxP (cycNext i ⟨j.val / 2, by have := j.isLt; omega⟩),
       idxQ ⟨j.val / 2, by have := j.isLt; omega⟩)
  have hpair_inj : Function.Injective pairMap := by
    intro j₁ j₂ h
    have hq : idxQ ⟨j₁.val / 2, by have := j₁.isLt; omega⟩ =
        idxQ ⟨j₂.val / 2, by have := j₂.isLt; omega⟩ := by
      have := congrArg Prod.snd h; dsimp only [pairMap] at this; split_ifs at this <;> exact this
    have ha_eq : (⟨j₁.val / 2, by have := j₁.isLt; omega⟩ : Fin i) =
        ⟨j₂.val / 2, by have := j₂.isLt; omega⟩ := hidxQ_inj hq
    have hdiv : j₁.val / 2 = j₂.val / 2 := congrArg Fin.val ha_eq
    have hne_next : cycNext i ⟨j₁.val / 2, by have := j₁.isLt; omega⟩ ≠
        ⟨j₁.val / 2, by have := j₁.isLt; omega⟩ := fun heq ↦ by
      have := cycDist_cycNext hi (⟨j₁.val / 2, by have := j₁.isLt; omega⟩ : Fin i)
      rw [heq, cycDist_self] at this; omega
    by_cases he1 : Even j₁.val <;> by_cases he2 : Even j₂.val
    · rcases he1 with ⟨_, _⟩; rcases he2 with ⟨_, _⟩; exact Fin.ext (by omega)
    · exfalso; have hp := congrArg Prod.fst h; dsimp only [pairMap] at hp
      rw [ite_eq_left he1, ite_eq_right he2, ← ha_eq] at hp
      exact hne_next (hidxP_mono.injective hp.symm)
    · exfalso; have hp := congrArg Prod.fst h; dsimp only [pairMap] at hp
      rw [ite_eq_right he1, ite_eq_left he2, ← ha_eq] at hp
      exact hne_next (hidxP_mono.injective hp)
    · have ho1 := Nat.not_even_iff_odd.mp he1; have ho2 := Nat.not_even_iff_odd.mp he2
      rcases ho1 with ⟨_, _⟩; rcases ho2 with ⟨_, _⟩; exact Fin.ext (by omega)
  have hsub : Finset.univ.image pairMap ⊆ crossSet := by
    intro p hp; rcases Finset.mem_image.mp hp with ⟨j, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [pairMap]; split_ifs
    · exact Or.inl (hcross_both _).1
    · exact Or.inr (hcross_both _).2
  have hcross_eq : crossSet = Finset.univ.image pairMap := by
    have hcc := crossingCount_eq_two_mul_of_two_le hdisj (Or.inl hP_inc) (Or.inl hQ_inc) hi
    have hcard_eq : crossSet.card = crossingCount P Q :=
      Finset.card_bij (fun p _ ↦ p)
        (fun p hp ↦ by simpa [crossSet] using hp)
        (fun _ _ _ _ h ↦ h)
        (fun p hp ↦ ⟨p, by simpa [crossSet] using hp, rfl⟩)
    refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [Finset.card_image_of_injective _ hpair_inj, Finset.card_univ, Fintype.card_fin,
      hcard_eq, hcc]
  have hsum_all : crossingSum σ P Q =
      ∑ p ∈ crossSet,
        dirCrossingSign σ (P.dirEdge p.1).1 (P.dirEdge p.1).2
          (Q.dirEdge p.2).1 (Q.dirEdge p.2).2 := by
    rw [crossingSum_def, ← Fintype.sum_prod_type',
      ← Finset.sum_subset (Finset.subset_univ crossSet)]
    intro p _ hp; rw [Finset.mem_filter, and_iff_right (Finset.mem_univ p)] at hp
    exact dirCrossingSign_eq_zero_of_not_crosses σ _ _ _ _ hp
  rw [hsum_all, hcross_eq, Finset.sum_image (fun _ _ _ _ h ↦ hpair_inj h)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [pairMap]; simp only [Function.Embedding.coeFn_mk]
  have hj_lt := j.isLt
  by_cases hj : Even j.val
  · rw [ite_eq_left hj]; rcases hj with ⟨a, ha⟩
    have hja : j.val = 2 * a := by omega
    have ha_lt : a < i := by omega
    have hj_eq : j = ⟨2 * a, by omega⟩ := Fin.ext hja
    have hnext_j : cycNext (2 * i) j = ⟨2 * a + 1, by omega⟩ := by
      apply Fin.ext; rw [cycNext_def]; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hf1 : (⟨j.val / 2, by omega⟩ : Fin i) = ⟨a, ha_lt⟩ := Fin.ext (by dsimp only; omega)
    rw [hf1, hnext_j]
    have hne_e : eFun ⟨2 * a, by omega⟩ ≠ eFun ⟨2 * a + 1, by omega⟩ :=
      heFun_inj.ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
    have hflip := ite_height_lt_flip σ hne_e
    rw [heFun_even a ha_lt, heFun_odd a ha_lt] at hflip
    simp only [hj_eq, heFun_even a ha_lt, heFun_odd a ha_lt]
    exact (dirCrossingSign_of_crossesPosDir σ (hidxP_mem ⟨a, ha_lt⟩) (hidxQ_int ⟨a, ha_lt⟩)
      (hcross_both ⟨a, ha_lt⟩).1).trans hflip
  · rw [ite_eq_right hj]; rcases Nat.not_even_iff_odd.mp hj with ⟨a, ha⟩
    have ha_lt : a < i := by omega
    have hj_eq : j = ⟨2 * a + 1, by omega⟩ := Fin.ext ha
    have hf1 : (⟨j.val / 2, by omega⟩ : Fin i) = ⟨a, ha_lt⟩ := Fin.ext (by dsimp only; omega)
    rw [hf1]
    simp only [hj_eq, heFun_odd a ha_lt]
    by_cases hlast : a + 1 = i
    · have hnext_j : cycNext (2 * P.interiorEdgeCount) ⟨2 * a + 1, by omega⟩ =
          ⟨2 * 0, by omega⟩ := by
        apply Fin.ext; rw [cycNext_def]; dsimp only
        rw [show 2 * a + 1 + 1 = 2 * i by omega, Nat.mod_self]
      have hnext_a : cycNext i ⟨a, ha_lt⟩ = ⟨0, by omega⟩ := by
        apply Fin.ext; rw [cycNext_def]; dsimp only; rw [hlast, Nat.mod_self]
      have hne_e : eFun ⟨2 * a + 1, by omega⟩ ≠ eFun ⟨2 * 0, by omega⟩ :=
        heFun_inj.ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
      have hflip := ite_height_lt_flip σ hne_e
      rw [heFun_even 0 (by omega), heFun_odd a ha_lt] at hflip
      rw [hnext_j, hnext_a]
      simp only [heFun_even 0 (by omega)]
      exact (dirCrossingSign_of_crossesNegDir σ
        (hidxP_mem ⟨0, by omega⟩) (hidxQ_int ⟨a, ha_lt⟩)
        (hnext_a ▸ (hcross_both ⟨a, ha_lt⟩).2)).trans hflip
    · have ha1_lt : a + 1 < i := by omega
      have hnext_j : cycNext (2 * P.interiorEdgeCount) ⟨2 * a + 1, by omega⟩ =
          ⟨2 * (a + 1), by omega⟩ := by
        apply Fin.ext; rw [cycNext_def]; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hnext_a : cycNext i ⟨a, ha_lt⟩ = ⟨a + 1, ha1_lt⟩ := by
        apply Fin.ext; rw [cycNext_def]; dsimp only; exact Nat.mod_eq_of_lt ha1_lt
      have hne_e : eFun ⟨2 * a + 1, by omega⟩ ≠ eFun ⟨2 * (a + 1), by omega⟩ :=
        heFun_inj.ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
      have hflip := ite_height_lt_flip σ hne_e
      rw [heFun_even (a + 1) ha1_lt, heFun_odd a ha_lt] at hflip
      rw [hnext_j, hnext_a]
      simp only [heFun_even (a + 1) ha1_lt]
      exact (dirCrossingSign_of_crossesNegDir σ
        (hidxP_mem ⟨a + 1, ha1_lt⟩) (hidxQ_int ⟨a, ha_lt⟩)
        (hnext_a ▸ (hcross_both ⟨a, ha_lt⟩).2)).trans hflip

end AlternatingInteriorEdges

/-! ### Section 4: Theorem 5, Corollary 6, and Table 2 -/

section LinkingDistribution

private lemma eulerianLinkingCount_neg {i : ℕ} (hi : 2 ≤ i) (l : ℤ) :
    eulerianLinkingCount i (-l) = eulerianLinkingCount i l := by
  by_cases hl1 : 1 ≤ (i : ℤ) + l <;> by_cases hl2 : 1 ≤ (i : ℤ) + (-l)
  · rw [eulerianLinkingCount_of_one_le hl2, eulerianLinkingCount_of_one_le hl1]
    have hsub : ((i : ℤ) + (-l) - 1).toNat = (2 * i - 1) - 1 - ((i : ℤ) + l - 1).toNat := by omega
    rw [hsub]; exact Nat.eulerianNumber_sub (by omega) (by omega)
  · rw [eulerianLinkingCount_of_lt_one (not_le.mp hl2), eulerianLinkingCount_of_one_le hl1]
    exact (Nat.eulerianNumber_eq_zero_of_le (by omega) (by omega)).symm
  · rw [eulerianLinkingCount_of_one_le hl2, eulerianLinkingCount_of_lt_one (not_le.mp hl1)]
    exact Nat.eulerianNumber_eq_zero_of_le (by omega) (by omega)
  · omega

private lemma card_perm_linkingNumber_eq_of_strictMono {m n : ℕ}
    {P : OrientedCycle (m + n) m} {Q : OrientedCycle (m + n) n}
    (hdisj : DisjointCycles P Q)
    (hP : StrictMono P.verts) (hQ : StrictMono Q.verts)
    (hi : 2 ≤ P.interiorEdgeCount) (l : ℤ) :
    ((Finset.univ : Finset (Equiv.Perm (InteriorEdge (m + n)))).filter
        fun σ ↦ linkingNumber σ P Q = l).card *
      (2 * P.interiorEdgeCount - 1).factorial =
    Fintype.card (Equiv.Perm (InteriorEdge (m + n))) *
      eulerianLinkingCount P.interiorEdgeCount l := by
  classical
  set i := P.interiorEdgeCount
  obtain ⟨e, he⟩ := exists_alternatingInteriorEdges hdisj hP hQ hi
  have hlink_iff : ∀ σ : Equiv.Perm (InteriorEdge (m + n)),
      linkingNumber σ P Q = l ↔ (cycAscentCount (2 * i) (inducedPerm e σ) : ℤ) - (i : ℤ) = l := by
    intro σ
    have h2l := two_mul_linkingNumber σ hdisj
    rw [he σ] at h2l
    have hasc_eq :
        (∑ j : Fin (2 * i),
          if edgeHeight σ (e j) < edgeHeight σ (e (cycNext (2 * i) j))
          then (1 : ℤ) else -1) =
        2 * (cycAscentCount (2 * i) (inducedPerm e σ) : ℤ) - 2 * (i : ℤ) := by
      rw [cycAscentCount_def]
      simp_rw [inducedPerm_lt_iff e σ]
      have hsplit :
          (∑ j : Fin (2 * i),
            if edgeHeight σ (e j) < edgeHeight σ (e (cycNext (2 * i) j))
            then (1 : ℤ) else -1) =
          (∑ j : Fin (2 * i),
            if edgeHeight σ (e j) < edgeHeight σ (e (cycNext (2 * i) j)) then (1 : ℤ) else 0) -
          (∑ j : Fin (2 * i),
            if ¬ edgeHeight σ (e j) < edgeHeight σ (e (cycNext (2 * i) j))
            then (1 : ℤ) else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring
      rw [hsplit, Finset.sum_boole, Finset.sum_boole]
      have hcompl : (Finset.univ.filter fun j : Fin (2 * i) ↦
          ¬ edgeHeight σ (e j) < edgeHeight σ (e (cycNext (2 * i) j))) =
          (Finset.univ.filter fun j : Fin (2 * i) ↦
            edgeHeight σ (e j) < edgeHeight σ (e (cycNext (2 * i) j)))ᶜ := by ext j; simp
      rw [hcompl]
      have hcard := Finset.card_add_card_compl
        (Finset.univ.filter fun j : Fin (2 * i) ↦
          edgeHeight σ (e j) < edgeHeight σ (e (cycNext (2 * i) j)))
      rw [Fintype.card_fin] at hcard; omega
    rw [hasc_eq] at h2l
    refine ⟨fun hl ↦ ?_, fun hasc ↦ ?_⟩
    · rw [hl] at h2l; omega
    · omega
  have hfilt : ((Finset.univ : Finset (Equiv.Perm (InteriorEdge (m + n)))).filter
      fun σ ↦ linkingNumber σ P Q = l) =
      ((Finset.univ : Finset (Equiv.Perm (InteriorEdge (m + n)))).filter
        fun σ ↦ (cycAscentCount (2 * i) (inducedPerm e σ) : ℤ) - (i : ℤ) = l) := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hlink_iff]
  rw [hfilt]
  have hind := card_filter_inducedPerm e
    (fun τ : Equiv.Perm (Fin (2 * i)) ↦ (cycAscentCount (2 * i) τ : ℤ) - (i : ℤ) = l)
  have h2i_ne : 2 * P.interiorEdgeCount ≠ 0 := by change 2 * i ≠ 0; omega
  have hfac : (2 * P.interiorEdgeCount).factorial = 2 * i * (2 * i - 1).factorial :=
    (Nat.mul_factorial_pred h2i_ne).symm
  rw [card_filter_cycAscentCount_eq hi l, hfac] at hind
  apply Nat.mul_left_cancel (by omega : 0 < 2 * i)
  linarith

private lemma card_perm_linkingNumber_eq_of_isStrictlyIncreasing {m n : ℕ}
    {P : OrientedCycle (m + n) m} {Q : OrientedCycle (m + n) n}
    (hdisj : DisjointCycles P Q)
    (hP : P.IsStrictlyIncreasing) (hQ : Q.IsStrictlyIncreasing)
    (hi : 2 ≤ P.interiorEdgeCount) (l : ℤ) :
    ((Finset.univ : Finset (Equiv.Perm (InteriorEdge (m + n)))).filter
        fun σ ↦ linkingNumber σ P Q = l).card *
      (2 * P.interiorEdgeCount - 1).factorial =
    Fintype.card (Equiv.Perm (InteriorEdge (m + n))) *
      eulerianLinkingCount P.interiorEdgeCount l := by
  obtain ⟨sP, hsP⟩ := exists_shiftCycle_strictMono hP
  obtain ⟨sQ, hsQ⟩ := exists_shiftCycle_strictMono hQ
  have hdisj' : DisjointCycles (shiftCycle P sP) (shiftCycle Q sQ) := by
    simpa [disjointCycles_iff, range_shiftCycle] using hdisj
  have hi_eq : (shiftCycle P sP).interiorEdgeCount = P.interiorEdgeCount :=
    interiorEdgeCount_shiftCycle P sP
  have hlink_eq : ∀ σ : Equiv.Perm (InteriorEdge (m + n)),
      linkingNumber σ (shiftCycle P sP) (shiftCycle Q sQ) = linkingNumber σ P Q := fun σ ↦ by
    rw [linkingNumber_def, linkingNumber_def, crossingSum_shiftCycle_left,
      crossingSum_shiftCycle_right]
  have hmain := card_perm_linkingNumber_eq_of_strictMono hdisj' hsP hsQ (hi_eq ▸ hi) l
  simp_rw [hlink_eq, hi_eq] at hmain; exact hmain

/-- For two disjoint monotonic cycles `P` and `Q` in $K_{m+n}$ with a single interior edge each
(`P.interiorEdgeCount = 1`), the linking number vanishes identically across all book embeddings. -/
theorem linkingNumber_eq_zero_of_interiorEdgeCount_one {m n : ℕ}
    {P : OrientedCycle (m + n) m} {Q : OrientedCycle (m + n) n}
    (hdisj : DisjointCycles P Q) (hP : P.IsMonotonic) (hQ : Q.IsMonotonic)
    (hi : P.interiorEdgeCount = 1) (σ : Equiv.Perm (InteriorEdge (m + n))) :
    linkingNumber σ P Q = 0 := by
  classical
  have hzero := crossingCount_eq_zero_of_one hdisj hP hQ hi
  rw [linkingNumber_def, crossingSum_def]
  have hsum0 : (∑ r : Fin m, ∑ s : Fin n,
      dirCrossingSign σ (P.dirEdge r).1 (P.dirEdge r).2 (Q.dirEdge s).1 (Q.dirEdge s).2) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    refine dirCrossingSign_eq_zero_of_not_crosses σ _ _ _ _ fun hc ↦ ?_
    have hmem : (r, s) ∈ (Finset.univ : Finset (Fin m × Fin n)).filter fun p : Fin m × Fin n ↦
        CrossesPosDir (m + n) (P.dirEdge p.1).1 (P.dirEdge p.1).2
          (Q.dirEdge p.2).1 (Q.dirEdge p.2).2 ∨
        CrossesNegDir (m + n) (P.dirEdge p.1).1 (P.dirEdge p.1).2
          (Q.dirEdge p.2).1 (Q.dirEdge p.2).2 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
    have hpos : 0 < crossingCount P Q := Finset.card_pos.mpr ⟨(r, s), hmem⟩; omega
  rw [hsum0]; rfl

/-- Exact count identity for **Corollary 6**:
for two disjoint monotonic cycles `P` and `Q` in $K_{m+n}$ with common interior edge count
`i = P.interiorEdgeCount` (`2 ≤ i`), the number of book-embedding permutations realizing linking
number `l` satisfies `count * (2 * i - 1)! = (Fintype.card (Equiv.Perm (InteriorEdge (m + n)))) *
eulerianLinkingCount i l`. -/
theorem card_perm_linkingNumber_eq_of_isMonotonic {m n : ℕ}
    {P : OrientedCycle (m + n) m} {Q : OrientedCycle (m + n) n}
    (hdisj : DisjointCycles P Q) (hP : P.IsMonotonic) (hQ : Q.IsMonotonic)
    (hi : 2 ≤ P.interiorEdgeCount) (l : ℤ) :
    ((Finset.univ : Finset (Equiv.Perm (InteriorEdge (m + n)))).filter
        fun σ ↦ linkingNumber σ P Q = l).card *
      (2 * P.interiorEdgeCount - 1).factorial =
    Fintype.card (Equiv.Perm (InteriorEdge (m + n))) *
      eulerianLinkingCount P.interiorEdgeCount l := by
  have hrev_range : ∀ {N k : ℕ} (C : OrientedCycle N k),
      Set.range C.reverse.verts = Set.range C.verts := by
    intro N k C; ext x; simp only [Set.mem_range, OrientedCycle.reverse_verts]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨r.rev, hr⟩, fun ⟨r, hr⟩ ↦ ⟨r.rev, by simpa using hr⟩⟩
  have hfilt_eq : ∀ (P' : OrientedCycle (m + n) m) (Q' : OrientedCycle (m + n) n) (l' : ℤ),
      (∀ σ, linkingNumber σ P' Q' = l' ↔ linkingNumber σ P Q = l) →
      ((Finset.univ : Finset (Equiv.Perm (InteriorEdge (m + n)))).filter
        fun σ ↦ linkingNumber σ P Q = l) =
      ((Finset.univ : Finset (Equiv.Perm (InteriorEdge (m + n)))).filter
        fun σ ↦ linkingNumber σ P' Q' = l') := by
    intro P' Q' l' hiff; ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff]
  rcases hP with hP1 | hP2 <;> rcases hQ with hQ1 | hQ2
  · exact card_perm_linkingNumber_eq_of_isStrictlyIncreasing hdisj hP1 hQ1 hi l
  · have hdisj' : DisjointCycles P Q.reverse := by
      simpa [disjointCycles_iff, hrev_range] using hdisj
    have hmain := card_perm_linkingNumber_eq_of_isStrictlyIncreasing hdisj' hP1
      (OrientedCycle.isStrictlyIncreasing_reverse_iff.mpr hQ2) hi (-l)
    rw [hfilt_eq P Q.reverse (-l) fun σ ↦ by rw [linkingNumber_reverse_right σ hdisj]; omega,
      hmain, eulerianLinkingCount_neg hi l]
  · have hdisj' : DisjointCycles P.reverse Q := by
      simpa [disjointCycles_iff, hrev_range] using hdisj
    have hi_eq : P.reverse.interiorEdgeCount = P.interiorEdgeCount :=
      OrientedCycle.interiorEdgeCount_reverse P
    have hmain := card_perm_linkingNumber_eq_of_isStrictlyIncreasing hdisj'
      (OrientedCycle.isStrictlyIncreasing_reverse_iff.mpr hP2) hQ1 (hi_eq ▸ hi) (-l)
    rw [hi_eq] at hmain
    rw [hfilt_eq P.reverse Q (-l) fun σ ↦ by rw [linkingNumber_reverse_left σ hdisj]; omega,
      hmain, eulerianLinkingCount_neg hi l]
  · have hdisj' : DisjointCycles P.reverse Q.reverse := by
      simpa [disjointCycles_iff, hrev_range] using hdisj
    have hi_eq : P.reverse.interiorEdgeCount = P.interiorEdgeCount :=
      OrientedCycle.interiorEdgeCount_reverse P
    have hmain := card_perm_linkingNumber_eq_of_isStrictlyIncreasing hdisj'
      (OrientedCycle.isStrictlyIncreasing_reverse_iff.mpr hP2)
      (OrientedCycle.isStrictlyIncreasing_reverse_iff.mpr hQ2) (hi_eq ▸ hi) l
    have hdisj_r : DisjointCycles P.reverse Q := by
      simpa [disjointCycles_iff, hrev_range] using hdisj
    rw [hi_eq] at hmain
    rw [hfilt_eq P.reverse Q.reverse l fun σ ↦ by
      rw [linkingNumber_reverse_right σ hdisj_r, linkingNumber_reverse_left σ hdisj, neg_neg],
      hmain]

/-- **Corollary 6**: for two disjoint monotonic
cycles `P` and `Q` in $K_{m+n}$ with `2 ≤ P.interiorEdgeCount`, the proportion of random book
embeddings in which `P` and `Q` have linking number `l` equals
`eulerianLinkingProb P.interiorEdgeCount l`. -/
theorem prob_linkingNumber_eq_of_isMonotonic {m n : ℕ}
    {P : OrientedCycle (m + n) m} {Q : OrientedCycle (m + n) n}
    (hdisj : DisjointCycles P Q) (hP : P.IsMonotonic) (hQ : Q.IsMonotonic)
    (hi : 2 ≤ P.interiorEdgeCount) (l : ℤ) :
    (((Finset.univ : Finset (Equiv.Perm (InteriorEdge (m + n)))).filter
        fun σ ↦ linkingNumber σ P Q = l).card : ℚ) /
      (Fintype.card (Equiv.Perm (InteriorEdge (m + n))) : ℚ) =
    eulerianLinkingProb P.interiorEdgeCount l := by
  have hcard := congrArg (fun k : ℕ ↦ (k : ℚ))
    (card_perm_linkingNumber_eq_of_isMonotonic hdisj hP hQ hi l)
  push_cast at hcard; rw [eulerianLinkingProb_def]
  have hfac : (((2 * P.interiorEdgeCount - 1).factorial : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hperm : (Fintype.card (Equiv.Perm (InteriorEdge (m + n))) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [div_eq_div_iff hperm hfac]; linarith

/-- **Theorem 5**: for two disjoint strictly
increasing $n$-cycles `P` and `Q` in $K_{2n}$ with `n` interior edges each, the proportion of
random book embeddings in which `P` and `Q` have linking number `l` equals
`eulerianLinkingProb n l`. -/
theorem prob_linkingNumber_eq_of_isStrictlyIncreasing {n : ℕ}
    {P Q : OrientedCycle (n + n) n}
    (hdisj : DisjointCycles P Q)
    (hP : P.IsStrictlyIncreasing) (hQ : Q.IsStrictlyIncreasing)
    (hi : P.interiorEdgeCount = n) (l : ℤ) :
    (((Finset.univ : Finset (Equiv.Perm (InteriorEdge (n + n)))).filter
        fun σ ↦ linkingNumber σ P Q = l).card : ℚ) /
      (Fintype.card (Equiv.Perm (InteriorEdge (n + n))) : ℚ) =
    eulerianLinkingProb n l := by
  have hn : 2 ≤ n := by have := P.three_le; omega
  have hprob := prob_linkingNumber_eq_of_isMonotonic hdisj (Or.inl hP) (Or.inl hQ) (by omega) l
  rwa [hi] at hprob

/-- Table 2, row $i = 1$:
$A(1, 0) = 1$. -/
theorem eulerianLinkingCount_row_one : eulerianLinkingCount 1 0 = 1 := rfl
/-- Table 2, row $i = 2$:
$A(3, \ell + 1) = (1, 4, 1)$ for $\ell \in \{-1, 0, 1\}$. -/
theorem eulerianLinkingCount_row_two :
    eulerianLinkingCount 2 (-1) = 1 ∧ eulerianLinkingCount 2 0 = 4 ∧
      eulerianLinkingCount 2 1 = 1 := by decide
/-- Table 2, row $i = 3$:
$A(5, \ell + 2) = (1, 26, 66, 26, 1)$ for $\ell \in \{-2, -1, 0, 1, 2\}$. -/
theorem eulerianLinkingCount_row_three :
    eulerianLinkingCount 3 (-2) = 1 ∧ eulerianLinkingCount 3 (-1) = 26 ∧
      eulerianLinkingCount 3 0 = 66 ∧ eulerianLinkingCount 3 1 = 26 ∧
      eulerianLinkingCount 3 2 = 1 := by decide
/-- Table 2, row $i = 4$:
$A(7, \ell + 3) = (1, 120, 1191, 2416, 1191, 120, 1)$ for $\ell \in \{-3, \dots, 3\}$. -/
theorem eulerianLinkingCount_row_four :
    eulerianLinkingCount 4 (-3) = 1 ∧ eulerianLinkingCount 4 (-2) = 120 ∧
      eulerianLinkingCount 4 (-1) = 1191 ∧ eulerianLinkingCount 4 0 = 2416 ∧
      eulerianLinkingCount 4 1 = 1191 ∧ eulerianLinkingCount 4 2 = 120 ∧
      eulerianLinkingCount 4 3 = 1 := by
  simp only [eulerianLinkingCount_def]; norm_num
  simp only [Nat.eulerianNumber_zero_zero, Nat.eulerianNumber_zero_succ,
    Nat.eulerianNumber_succ_zero, Nat.eulerianNumber_succ_succ]; norm_num
end LinkingDistribution

/-! ### Section 4: Corollary 8 (overall linking-number distribution in $K_{2n}$) -/

section OverallLinkingDistribution
/-- Overall probability that two uniformly chosen disjoint
monotonic `n`-cycles in $K_{2n}$ have linking number `l` in a uniform random book embedding,
defined as the weighted average of `eulerianLinkingProb i l` over `DisjointMonotonicCyclePairEq n i`
for `1 ≤ i ≤ n`. -/
noncomputable def overallLinkingProb (n : ℕ) (l : ℤ) : ℚ :=
  (∑ i ∈ Finset.Icc 1 n,
    (Fintype.card (DisjointMonotonicCyclePairEq n i) : ℚ) * eulerianLinkingProb i l) /
  (∑ i ∈ Finset.Icc 1 n, (Fintype.card (DisjointMonotonicCyclePairEq n i) : ℚ))
/-- Definitional formula for `overallLinkingProb`. -/
theorem overallLinkingProb_def (n : ℕ) (l : ℤ) :
    overallLinkingProb n l =
      (∑ i ∈ Finset.Icc 1 n,
        (Fintype.card (DisjointMonotonicCyclePairEq n i) : ℚ) * eulerianLinkingProb i l) /
      (∑ i ∈ Finset.Icc 1 n, (Fintype.card (DisjointMonotonicCyclePairEq n i) : ℚ)) := rfl
/-- **Corollary 8**: for `3 ≤ n`, the overall linking-number
probability in $K_{2n}$ equals
$\frac{1}{\binom{2n-1}{n-1}} \sum_{i=1}^n \binom{n}{n-i}\binom{n-1}{n-i} P_i(\ell)$. -/
theorem overallLinkingProb_eq {n : ℕ} (hn : 3 ≤ n) (l : ℤ) :
    overallLinkingProb n l =
      (∑ i ∈ Finset.Icc 1 n,
        eulerianLinkingProb i l * (n.choose (n - i) : ℚ) * ((n - 1).choose (n - i) : ℚ)) /
      ((2 * n - 1).choose (n - 1) : ℚ) := by
  rw [overallLinkingProb_def]
  have hden : (∑ i ∈ Finset.Icc 1 n, (Fintype.card (DisjointMonotonicCyclePairEq n i) : ℚ)) =
      ((2 * n - 1).choose (n - 1) : ℚ) := by exact_mod_cast sum_card_disjointMonotonicCyclePairEq hn
  have hnum : (∑ i ∈ Finset.Icc 1 n,
      (Fintype.card (DisjointMonotonicCyclePairEq n i) : ℚ) * eulerianLinkingProb i l) =
      ∑ i ∈ Finset.Icc 1 n,
        eulerianLinkingProb i l * (n.choose (n - i) : ℚ) * ((n - 1).choose (n - i) : ℚ) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_Icc] at hi
    have hcard : (Fintype.card (DisjointMonotonicCyclePairEq n i) : ℚ) =
        (n.choose (n - i) : ℚ) * ((n - 1).choose (n - i) : ℚ) := by
      exact_mod_cast card_disjointMonotonicCyclePairEq hn hi.1 hi.2
    rw [hcard]; ring
  rw [hden, hnum]
/-- The second moment of `overallLinkingProb n` over `l ∈ [-(n - 1), n - 1]` coincides with
`totalMeanSquaredLinking n` for `3 ≤ n`. -/
theorem sum_sq_mul_overallLinkingProb_eq {n : ℕ} (hn : 3 ≤ n) :
    (∑ l ∈ Finset.Icc (-(n : ℤ) + 1) ((n : ℤ) - 1), (l : ℚ) ^ 2 * overallLinkingProb n l) =
      totalMeanSquaredLinking n := by
  simp_rw [overallLinkingProb_eq hn, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
  rw [totalMeanSquaredLinking_def, div_eq_mul_inv]
  refine congrArg (· * ((2 * n - 1).choose (n - 1) : ℚ)⁻¹) ?_
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_Icc] at hi
  have hfac : ∀ l : ℤ, (l : ℚ) ^ 2 *
      (eulerianLinkingProb i l * (n.choose (n - i) : ℚ) * ((n - 1).choose (n - i) : ℚ)) =
      ((n.choose (n - i) : ℚ) * ((n - 1).choose (n - i) : ℚ)) *
        ((l : ℚ) ^ 2 * eulerianLinkingProb i l) := fun l ↦ by ring
  simp_rw [hfac, ← Finset.mul_sum]
  refine congrArg (((n.choose (n - i) : ℚ) * ((n - 1).choose (n - i) : ℚ)) * ·) ?_
  rw [meanSquaredLinkingOfInteriorEdges_def]
  refine (Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun l _ hl ↦ ?_).symm
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hl; rw [eulerianLinkingProb_def]
  rcases hl with hlt | hgt
  · rw [eulerianLinkingCount_of_lt_one (by omega)]; simp
  · rw [eulerianLinkingCount_of_one_le (by omega),
      Nat.eulerianNumber_eq_zero_of_le (by omega) (by omega)]; simp
end OverallLinkingDistribution
end Papers.arxiv_2301_02082
