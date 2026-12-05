module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Papers.arxiv_2311_09314.MultimatroidBasic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.LocallyConvex.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.Geometry.Convex.SupportFunction

/-!
# Polymatroids, Simplex Expansions, and Multimatroid Independence Complexes

Definitions and basic theorems for polymatroids, Minkowski addition of polymatroids via Edmonds'
greedy theorem and support functions, unit simplices, Möbius simplex coefficients, independence
polytopes, and independence complexes used by `Papers.arxiv_2311_09314`.
-/

@[expose] public section

namespace Multimatroid

open scoped Pointwise

/-! ### 1. Zero-Extension Linear Map -/

section ZeroExtend

/-- Linear map extending a vector on `↥S` by zero outside `S`. -/
def zeroExtendLM {E : Type*} [DecidableEq E] (S : Finset E) : (↥S → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun y e := if h : e ∈ S then y ⟨e, h⟩ else 0
  map_add' y₁ y₂ := by
    ext e; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c y := by
    ext e; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

theorem zeroExtendLM_apply_mem {E : Type*} [DecidableEq E] {S : Finset E} (y : ↥S → ℝ)
    {e : E} (he : e ∈ S) : zeroExtendLM S y e = y ⟨e, he⟩ := by
  simp [zeroExtendLM, he]

theorem zeroExtendLM_apply_notMem {E : Type*} [DecidableEq E] {S : Finset E} (y : ↥S → ℝ)
    {e : E} (he : e ∉ S) : zeroExtendLM S y e = 0 := by
  simp [zeroExtendLM, he]

end ZeroExtend

/-! ### 2. Polymatroids and Minkowski Addition -/

section Polymatroid

/-- The polymatroid `P(f) = {x ∈ ℝ^α | x ≥ 0, ∀ S, ∑_{i ∈ S} x_i ≤ f(S)}`. -/
def polymatroid {α : Type*} (f : Finset α → ℝ) : Set (α → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∀ S : Finset α, ∑ i ∈ S, x i ≤ f S}

theorem mem_polymatroid_iff {α : Type*} {f : Finset α → ℝ} {x : α → ℝ} :
    x ∈ polymatroid f ↔ (∀ i, 0 ≤ x i) ∧ ∀ S : Finset α, ∑ i ∈ S, x i ≤ f S := Iff.rfl

theorem convex_polymatroid {α : Type*} (f : Finset α → ℝ) : Convex ℝ (polymatroid f) := by
  rintro x ⟨hx0, hxS⟩ y ⟨hy0, hyS⟩ a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx0 i)) (mul_nonneg hb (hy0 i)), fun S ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  calc a * ∑ i ∈ S, x i + b * ∑ i ∈ S, y i
      ≤ a * f S + b * f S :=
        add_le_add (mul_le_mul_of_nonneg_left (hxS S) ha) (mul_le_mul_of_nonneg_left (hyS S) hb)
    _ = (a + b) * f S := by ring
    _ = f S := by rw [hab, one_mul]

theorem isCompact_polymatroid {α : Type*} (f : Finset α → ℝ) :
    IsCompact (polymatroid f) := by
  have hclosed : IsClosed (polymatroid f) := by
    have heq : polymatroid f =
        (⋂ i : α, {x : α → ℝ | 0 ≤ x i}) ∩
        (⋂ S : Finset α, {x : α → ℝ | ∑ i ∈ S, x i ≤ f S}) := by
      ext x; simp [polymatroid]
    rw [heq]
    have hcont : ∀ S : Finset α, Continuous (fun x : α → ℝ ↦ ∑ i ∈ S, x i) := fun S ↦ by
      classical
      induction S using Finset.induction_on with
      | empty => simpa using (continuous_const : Continuous fun _ : α → ℝ ↦ (0 : ℝ))
      | @insert a s ha ih =>
        simpa [Finset.sum_insert ha, Pi.add_def] using (continuous_apply a).add ih
    exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_iInter fun S ↦ isClosed_le (hcont S) continuous_const)
  have hsub : polymatroid f ⊆ Set.univ.pi fun i : α ↦ Set.Icc (0 : ℝ) (f {i}) := by
    rintro x ⟨hx0, hxS⟩ i _
    exact ⟨hx0 i, by simpa using hxS {i}⟩
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

theorem IsPolymatroidFn.zero_mem_polymatroid {α : Type*} [DecidableEq α] {f : Finset α → ℝ}
    (hf : IsPolymatroidFn f) : (0 : α → ℝ) ∈ polymatroid f :=
  ⟨fun _ ↦ le_rfl, fun S ↦ by
    simp only [Pi.zero_apply, Finset.sum_const_zero]
    rw [← hf.map_empty]
    exact hf.monotone (Finset.empty_subset S)⟩

private noncomputable def polymatroidBody {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (hf : IsPolymatroidFn f) : ConvexBody (α → ℝ) where
  carrier := polymatroid f
  convex' := convex_polymatroid f
  isCompact' := isCompact_polymatroid f
  nonempty' := ⟨0, hf.zero_mem_polymatroid⟩

/-- Every function `w : α → ℝ` on a finite type admits an enumeration sorting its values in
nonincreasing order. -/
theorem exists_equiv_antitone {α : Type*} [Fintype α] (w : α → ℝ) :
    ∃ e : Fin (Fintype.card α) ≃ α, Antitone (w ∘ e) := by
  let e₀ : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  let σ : Equiv.Perm (Fin (Fintype.card α)) := Tuple.sort (fun i ↦ -(w (e₀ i)))
  refine ⟨σ.trans e₀, fun i j hij ↦ ?_⟩
  have h := Tuple.monotone_sort (fun k ↦ -(w (e₀ k))) hij
  simpa [Function.comp, σ] using h

private lemma greedy_mem_polymatroid {α : Type*} [Fintype α] [DecidableEq α]
    {f : Finset α → ℝ} (hf : IsPolymatroidFn f) (w : α → ℝ)
    (e : Fin (Fintype.card α) ≃ α) :
    let n := Fintype.card α
    let pref : ℕ → Finset α := fun k ↦ (Finset.univ.filter fun j : Fin n ↦ j.1 < k).image e
    let x : α → ℝ := fun a ↦
      if 0 < w a then f (pref ((e.symm a).1 + 1)) - f (pref (e.symm a).1) else 0
    x ∈ polymatroid f := by
  intro n pref x
  have hpref_mono : ∀ k, pref k ⊆ pref (k + 1) := fun k ↦
    Finset.image_subset_image fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_of_lt (Finset.mem_filter.mp hj).2⟩
  have hpref_succ : ∀ k : Fin n, pref (k.1 + 1) = insert (e k) (pref k.1) := fun k ↦ by
    ext a
    simp only [pref, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact Or.inr ⟨j, hlt, rfl⟩
      · exact Or.inl (congrArg e (Fin.ext heq))
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨k, Nat.lt_succ_self _, rfl⟩
      · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
  have hpref_notMem : ∀ k : Fin n, e k ∉ pref k.1 := fun k hk ↦ by
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hk
    have hjk := e.injective heq
    have := (Finset.mem_filter.mp hj).2
    rw [hjk] at this
    exact lt_irrefl _ this
  refine ⟨fun a ↦ ?_, fun A ↦ ?_⟩
  · dsimp only [x]
    split_ifs
    · linarith [hf.monotone (hpref_mono (e.symm a).1)]
    · exact le_rfl
  · suffices h : ∀ k (hk : k ≤ n), ∑ a ∈ A ∩ pref k, x a ≤ f (A ∩ pref k) by
      have huniv : pref n = Finset.univ := by
        ext a
        simp only [pref, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨e.symm a, (e.symm a).2, e.apply_symm_apply a⟩
      simpa [huniv] using h n le_rfl
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : pref 0 = ∅ := by simp [pref]
      simp [h0, hf.map_empty]
    | succ k ih =>
      intro hk
      let kf : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
      have hih := ih (Nat.le_of_succ_le hk)
      have hstep : pref (k + 1) = insert (e kf) (pref k) := hpref_succ kf
      by_cases heA : e kf ∈ A
      · have hinter : A ∩ pref (k + 1) = insert (e kf) (A ∩ pref k) := by
          rw [hstep, Finset.inter_insert_of_mem heA]
        have hnot : e kf ∉ A ∩ pref k := fun h ↦ hpref_notMem kf (Finset.mem_inter.mp h).2
        rw [hinter, Finset.sum_insert hnot]
        dsimp only [x]
        rw [Equiv.symm_apply_apply]
        by_cases hw : 0 < w (e kf)
        · simp only [hw, ↓reduceIte]
          have hu : (A ∩ pref (k + 1)) ∪ pref k = pref (k + 1) := by
            rw [hinter, hstep]; ext a; simp only [Finset.mem_union, Finset.mem_insert,
              Finset.mem_inter]; tauto
          have hi : (A ∩ pref (k + 1)) ∩ pref k = A ∩ pref k := by
            rw [hinter]; ext a; simp only [Finset.mem_inter, Finset.mem_insert]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.elim (fun h ↦ h ▸ heA) And.left, h2⟩,
              fun ⟨h1, h2⟩ ↦ ⟨Or.inr ⟨h1, h2⟩, h2⟩⟩
          have hsub := hf.submodular.apply (A ∩ pref (k + 1)) (pref k)
          change f ((A ∩ pref (k + 1)) ∪ pref k) + f ((A ∩ pref (k + 1)) ∩ pref k) ≤
            f (A ∩ pref (k + 1)) + f (pref k) at hsub
          rw [hu, hi, hinter] at hsub
          linarith
        · simp only [hw, ↓reduceIte, zero_add]
          exact hih.trans (hf.monotone (Finset.subset_insert _ _))
      · have hinter : A ∩ pref (k + 1) = A ∩ pref k := by
          rw [hstep, Finset.inter_insert_of_notMem heA]
        rw [hinter]
        exact hih

private lemma supportFun_polymatroidBody {α : Type*} [Fintype α] [DecidableEq α]
    {f : Finset α → ℝ} (hf : IsPolymatroidFn f) (φ : StrongDual ℝ (α → ℝ)) :
    let w : α → ℝ := fun a ↦ φ (Pi.single a 1)
    ∀ (e : Fin (Fintype.card α) ≃ α), Antitone (w ∘ e) →
      (polymatroidBody f hf).supportFun φ =
        ∑ k : Fin (Fintype.card α),
          max (w (e k)) 0 *
            (f ((Finset.univ.filter fun j : Fin (Fintype.card α) ↦ j.1 < k.1 + 1).image e) -
              f ((Finset.univ.filter fun j : Fin (Fintype.card α) ↦ j.1 < k.1).image e)) := by
  intro w e hanti
  let n := Fintype.card α
  let pref : ℕ → Finset α := fun k ↦ (Finset.univ.filter fun j : Fin n ↦ j.1 < k).image e
  let x : α → ℝ := fun a ↦
    if 0 < w a then f (pref ((e.symm a).1 + 1)) - f (pref (e.symm a).1) else 0
  have hφ_eq : ∀ y : α → ℝ, φ y = ∑ k : Fin n, w (e k) * y (e k) := fun y ↦ by
    have hy : y = ∑ a : α, y a • Pi.single a (1 : ℝ) := by
      ext b; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hy]
    rw [map_sum, ← e.sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hx_mem : x ∈ polymatroidBody f hf := greedy_mem_polymatroid hf w e
  have hx_val : φ x = ∑ k : Fin n, max (w (e k)) 0 * (f (pref (k.1 + 1)) - f (pref k.1)) := by
    rw [hφ_eq x]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [x]
    rw [Equiv.symm_apply_apply]
    by_cases hw : 0 < w (e k)
    · simp [hw, max_eq_left hw.le]
    · simp [hw, max_eq_right (not_lt.mp hw)]
  refine le_antisymm ((polymatroidBody f hf).supportFun_le_iff.mpr fun y hy ↦ ?_) ?_
  · rw [hφ_eq y]
    let w' : ℕ → ℝ := fun k ↦ if hk : k < n then max (w (e ⟨k, hk⟩)) 0 else 0
    have hstep1 : ∑ k : Fin n, w (e k) * y (e k) ≤ ∑ k : Fin n, max (w (e k)) 0 * y (e k) :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (le_max_left _ _) (hy.1 (e k))
    have habel : ∀ (u : ℕ → ℝ), (u 0 = 0) →
        ∑ k : Fin n, max (w (e k)) 0 * (u (k.1 + 1) - u k.1) =
          ∑ k : Fin n, (w' k.1 - w' (k.1 + 1)) * u (k.1 + 1) := by
      intro u hu0
      have h1 : ∀ k : Fin n,
          max (w (e k)) 0 * (u (k.1 + 1) - u k.1) =
            (w' k.1 - w' (k.1 + 1)) * u (k.1 + 1) +
              (w' (k.1 + 1) * u (k.1 + 1) - w' k.1 * u k.1) := fun k ↦ by
        have hw' : w' k.1 = max (w (e k)) 0 := by simp [w', k.2]
        rw [hw']; ring
      simp_rw [h1, Finset.sum_add_distrib]
      have htel : ∑ k : Fin n, (w' (k.1 + 1) * u (k.1 + 1) - w' k.1 * u k.1) = 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun i ↦ w' (i + 1) * u (i + 1) - w' i * u i) n,
          Finset.sum_range_sub (fun i ↦ w' i * u i) n]
        simp [w', hu0]
      rw [htel, add_zero]
    let uy : ℕ → ℝ := fun k ↦ ∑ a ∈ pref k, y a
    let uf : ℕ → ℝ := fun k ↦ f (pref k)
    have huy0 : uy 0 = 0 := by simp [uy, pref]
    have huf0 : uf 0 = 0 := by
      have : pref 0 = ∅ := by simp [pref]
      simp [uf, this, hf.map_empty]
    have huy_diff : ∀ k : Fin n, uy (k.1 + 1) - uy k.1 = y (e k) := fun k ↦ by
      have hsucc : pref (k.1 + 1) = insert (e k) (pref k.1) := by
        ext a
        simp only [pref, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert]
        constructor
        · rintro ⟨j, hj, rfl⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
          · exact Or.inr ⟨j, hlt, rfl⟩
          · exact Or.inl (congrArg e (Fin.ext heq))
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · exact ⟨k, Nat.lt_succ_self _, rfl⟩
          · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
      have hnot : e k ∉ pref k.1 := fun hk ↦ by
        obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hk
        have hjk := e.injective heq
        have := (Finset.mem_filter.mp hj).2
        rw [hjk] at this
        exact lt_irrefl _ this
      simp only [uy, hsucc, Finset.sum_insert hnot]
      ring
    have hw'_anti : ∀ k : Fin n, 0 ≤ w' k.1 - w' (k.1 + 1) := fun k ↦ by
      dsimp only [w']
      split_ifs with h1 h2
      · have hle : w (e ⟨k.1 + 1, h2⟩) ≤ w (e ⟨k.1, h1⟩) := hanti (Nat.le_succ k.1)
        linarith [max_le_max_right (0 : ℝ) hle]
      · exact sub_nonneg.mpr (le_max_right _ _)
      · exact absurd k.2 h1
      · exact absurd k.2 h1
    calc ∑ k : Fin n, w (e k) * y (e k)
        ≤ ∑ k : Fin n, max (w (e k)) 0 * y (e k) := hstep1
      _ = ∑ k : Fin n, max (w (e k)) 0 * (uy (k.1 + 1) - uy k.1) := by
            refine Finset.sum_congr rfl fun k _ ↦ by rw [huy_diff k]
      _ = ∑ k : Fin n, (w' k.1 - w' (k.1 + 1)) * uy (k.1 + 1) := habel uy huy0
      _ ≤ ∑ k : Fin n, (w' k.1 - w' (k.1 + 1)) * uf (k.1 + 1) :=
            Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (hy.2 (pref (k.1 + 1))) (hw'_anti k)
      _ = ∑ k : Fin n, max (w (e k)) 0 * (uf (k.1 + 1) - uf k.1) := (habel uf huf0).symm
  · rw [← hx_val]
    exact (polymatroidBody f hf).apply_le_supportFun φ hx_mem

/-- Minkowski addition of polymatroids equals the polymatroid of the summed rank functions. -/
theorem polymatroid_add {α : Type*} [Finite α] [DecidableEq α] {f g : Finset α → ℝ}
    (hf : IsPolymatroidFn f) (hg : IsPolymatroidFn g) :
    polymatroid f + polymatroid g = polymatroid (fun S ↦ f S + g S) := by
  let _ := Fintype.ofFinite α
  have hfg : IsPolymatroidFn (fun S ↦ f S + g S) :=
    ⟨by simp [hf.map_empty, hg.map_empty],
      fun _ _ h ↦ add_le_add (hf.monotone h) (hg.monotone h),
      hf.submodular.add hg.submodular⟩
  have hbody :
      polymatroidBody f hf + polymatroidBody g hg = polymatroidBody (fun S ↦ f S + g S) hfg := by
    rw [ConvexBody.eq_iff_supportFun_eq]
    funext φ
    obtain ⟨e, he⟩ := exists_equiv_antitone (fun a ↦ φ (Pi.single a 1))
    rw [ConvexBody.supportFun_add, supportFun_polymatroidBody hf φ e he,
      supportFun_polymatroidBody hg φ e he, supportFun_polymatroidBody hfg φ e he,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  exact congrArg (fun K : ConvexBody (α → ℝ) ↦ (K : Set (α → ℝ))) hbody

/-- Nonnegative scalar multiplication of a polymatroid scales its rank function. -/
theorem smul_polymatroid {α : Type*} [DecidableEq α] {c : ℝ} (hc : 0 ≤ c) {f : Finset α → ℝ}
    (hf : IsPolymatroidFn f) :
    c • polymatroid f = polymatroid (fun S ↦ c * f S) := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · ext x
    simp only [zero_mul, Set.mem_smul_set, zero_smul, mem_polymatroid_iff]
    constructor
    · rintro ⟨_, _, rfl⟩
      exact ⟨fun _ ↦ le_rfl, fun _ ↦ by simp⟩
    · rintro ⟨hx0, hxle⟩
      refine ⟨0, hf.zero_mem_polymatroid, ?_⟩
      ext i
      have hle : x i ≤ 0 := by simpa using hxle {i}
      simp only [Pi.zero_apply]
      linarith [hx0 i]
  · ext x
    simp only [Set.mem_smul_set, mem_polymatroid_iff]
    constructor
    · rintro ⟨y, ⟨hy0, hyle⟩, rfl⟩
      refine ⟨fun i ↦ mul_nonneg hcpos.le (hy0 i), fun S ↦ ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hyle S) hcpos.le
    · rintro ⟨hx0, hxle⟩
      refine ⟨c⁻¹ • x, ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hcpos.le) (hx0 i), fun S ↦ ?_⟩,
        smul_inv_smul₀ hcpos.ne' x⟩
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      calc c⁻¹ * ∑ i ∈ S, x i ≤ c⁻¹ * (c * f S) :=
            mul_le_mul_of_nonneg_left (hxle S) (inv_nonneg.mpr hcpos.le)
        _ = f S := inv_mul_cancel_left₀ hcpos.ne' (f S)

/-- Finite Minkowski sum of nonnegatively scaled polymatroids. -/
theorem finsetSum_smul_polymatroid {α ι : Type*} [Finite α] [DecidableEq α]
    (s : Finset ι) {c : ι → ℝ} {f : ι → Finset α → ℝ}
    (hc : ∀ i ∈ s, 0 ≤ c i) (hf : ∀ i ∈ s, IsPolymatroidFn (f i)) :
    ∑ i ∈ s, c i • polymatroid (f i) = polymatroid (fun B ↦ ∑ i ∈ s, c i * f i B) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext x
    simp only [Finset.sum_empty, Set.mem_zero, mem_polymatroid_iff]
    constructor
    · rintro rfl; exact ⟨fun _ ↦ le_rfl, fun _ ↦ by simp⟩
    · rintro ⟨hx0, hxle⟩
      ext i
      have hle : x i ≤ 0 := by simpa using hxle {i}
      simp only [Pi.zero_apply]
      linarith [hx0 i]
  | @insert a s ha ih =>
    have hca : 0 ≤ c a := hc a (Finset.mem_insert_self a s)
    have hfa : IsPolymatroidFn (f a) := hf a (Finset.mem_insert_self a s)
    have hcs : ∀ i ∈ s, 0 ≤ c i := fun i hi ↦ hc i (Finset.mem_insert_of_mem hi)
    have hfs : ∀ i ∈ s, IsPolymatroidFn (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfn_a : IsPolymatroidFn (fun B ↦ c a * f a B) := by
      refine ⟨by simp [hfa.map_empty],
        fun _ _ h ↦ mul_le_mul_of_nonneg_left (hfa.monotone h) hca, ?_⟩
      rw [TauCeti.isSubmodular_def]
      intro A B
      change c a * f a (A ∪ B) + c a * f a (A ∩ B) ≤ c a * f a A + c a * f a B
      have := mul_le_mul_of_nonneg_left (hfa.submodular.apply A B) hca
      linarith
    have hfn_s : IsPolymatroidFn (fun B ↦ ∑ i ∈ s, c i * f i B) := by
      refine ⟨Finset.sum_eq_zero fun i hi ↦ by rw [(hfs i hi).map_empty, mul_zero],
        fun _ _ h ↦ Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left ((hfs i hi).monotone h) (hcs i hi), ?_⟩
      rw [TauCeti.isSubmodular_def]
      intro A B
      change (∑ i ∈ s, c i * f i (A ∪ B)) + (∑ i ∈ s, c i * f i (A ∩ B)) ≤
        (∑ i ∈ s, c i * f i A) + (∑ i ∈ s, c i * f i B)
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i hi ↦ by
        have := mul_le_mul_of_nonneg_left ((hfs i hi).submodular.apply A B) (hcs i hi)
        linarith
    rw [Finset.sum_insert ha, smul_polymatroid hca hfa, ih hcs hfs, polymatroid_add hfn_a hfn_s]
    congr 1; funext B; rw [Finset.sum_insert ha]

end Polymatroid

/-! ### 3. Unit Simplices, Simplex Ranks, and Möbius Coefficients -/

section Simplices

/-- Rank function of the unit coordinate simplex `Δ_S`: `0` if `B` is disjoint from `S`,
else `1`. -/
def simplexRank {α : Type*} [DecidableEq α] (S B : Finset α) : ℝ :=
  if Disjoint B S then 0 else 1

theorem simplexRank_apply {α : Type*} [DecidableEq α] (S B : Finset α) :
    simplexRank S B = if Disjoint B S then 0 else 1 := rfl

@[simp] theorem simplexRank_empty {α : Type*} [DecidableEq α] (S : Finset α) :
    simplexRank S ∅ = 0 := by
  simp [simplexRank_apply]

theorem isPolymatroidFn_simplexRank {α : Type*} [DecidableEq α] (S : Finset α) :
    IsPolymatroidFn (simplexRank S) := by
  refine ⟨simplexRank_empty S, fun A B hAB ↦ ?_, ?_⟩
  · simp only [simplexRank_apply]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact zero_le_one
    · exact absurd (Disjoint.mono_left hAB h2) h1
    · exact le_rfl
  · rw [TauCeti.isSubmodular_def]
    intro A B
    change simplexRank S (A ∪ B) + simplexRank S (A ∩ B) ≤ simplexRank S A + simplexRank S B
    simp only [simplexRank_apply, Finset.disjoint_union_left]
    by_cases hA : Disjoint A S <;> by_cases hB : Disjoint B S
    · have hAB : Disjoint (A ∩ B) S := Disjoint.mono_left Finset.inter_subset_left hA
      simp [hA, hB, hAB]
    · have hAB : Disjoint (A ∩ B) S := Disjoint.mono_left Finset.inter_subset_left hA
      simp [hA, hB, hAB]
    · have hAB : Disjoint (A ∩ B) S := Disjoint.mono_left Finset.inter_subset_right hB
      simp [hA, hB, hAB]
    · simp only [hA, hB, and_self, ↓reduceIte]
      split_ifs <;> norm_num

/-- The coordinate unit simplex `Δ_S = conv({0} ∪ {e_i | i ∈ S})` in `α → ℝ`. -/
noncomputable def unitSimplex {α : Type*} [DecidableEq α] (S : Finset α) : Set (α → ℝ) :=
  convexHull ℝ (insert (0 : α → ℝ) ((fun i ↦ Pi.single i (1 : ℝ)) '' (S : Set α)))

theorem unitSimplex_def {α : Type*} [DecidableEq α] (S : Finset α) :
    unitSimplex S =
      convexHull ℝ (insert (0 : α → ℝ) ((fun i ↦ Pi.single i (1 : ℝ)) '' (S : Set α))) := rfl

/-- `unitSimplex S` coincides with `polymatroid (simplexRank S)`. -/
theorem unitSimplex_eq_polymatroid {α : Type*} [DecidableEq α] (S : Finset α) :
    unitSimplex S = polymatroid (simplexRank S) := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [unitSimplex_def]
    refine convexHull_min ?_ (convex_polymatroid (simplexRank S))
    rintro v (rfl | ⟨i, hi, rfl⟩)
    · exact (isPolymatroidFn_simplexRank S).zero_mem_polymatroid
    · refine ⟨fun j ↦ by by_cases h : j = i <;> simp [h], fun B ↦ ?_⟩
      simp only [simplexRank_apply]
      by_cases hiB : i ∈ B
      · have hnd : ¬ Disjoint B S := fun hd ↦ Finset.disjoint_left.mp hd hiB hi
        simp only [hnd, ↓reduceIte]
        rw [Finset.sum_eq_single i (fun j _ hji ↦ Pi.single_eq_of_ne hji 1)
          (fun h ↦ absurd hiB h), Pi.single_eq_same]
      · have hzero : ∑ j ∈ B, Pi.single i (1 : ℝ) j = 0 :=
          Finset.sum_eq_zero fun j hj ↦
            Pi.single_eq_of_ne (show j ≠ i from fun h ↦ hiB (h ▸ hj)) 1
        rw [hzero]; split_ifs <;> norm_num
  · intro x hx
    rw [mem_polymatroid_iff] at hx
    have hx_zero : ∀ i ∉ S, x i = 0 := fun i hi ↦ by
      have hdisj : Disjoint ({i} : Finset α) S := Finset.disjoint_singleton_left.mpr hi
      have hle := hx.2 {i}
      simp only [Finset.sum_singleton, simplexRank_apply, hdisj, ↓reduceIte] at hle
      linarith [hx.1 i]
    have hsum_le : ∑ i ∈ S, x i ≤ 1 := by
      have hle := hx.2 S
      simp only [simplexRank_apply] at hle
      split_ifs at hle <;> linarith
    let w : Option ↥S → ℝ := fun o ↦ match o with
      | none => 1 - ∑ i ∈ S, x i
      | some i => x i.1
    let z : Option ↥S → (α → ℝ) := fun o ↦ match o with
      | none => 0
      | some i => Pi.single i.1 (1 : ℝ)
    have hw_nn : ∀ o ∈ (Finset.univ : Finset (Option ↥S)), 0 ≤ w o := fun o _ ↦ by
      cases o with
      | none => dsimp only [w]; linarith
      | some i => exact hx.1 i.1
    have hw_sum : ∑ o ∈ (Finset.univ : Finset (Option ↥S)), w o = 1 := by
      rw [Fintype.sum_option]
      simp only [w, Finset.univ_eq_attach, Finset.sum_attach S x]
      ring
    have hz_mem : ∀ o ∈ (Finset.univ : Finset (Option ↥S)),
        z o ∈ insert (0 : α → ℝ) ((fun i ↦ Pi.single i (1 : ℝ)) '' (S : Set α)) := fun o _ ↦ by
      cases o with
      | none => exact Set.mem_insert _ _
      | some i => exact Set.mem_insert_of_mem _ ⟨i.1, i.2, rfl⟩
    have hx_eq : ∑ o ∈ (Finset.univ : Finset (Option ↥S)), w o • z o = x := by
      rw [Fintype.sum_option]
      simp only [w, z, smul_zero, zero_add]
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
        mul_zero]
      by_cases hj : j ∈ S
      · rw [Finset.sum_eq_single (⟨j, hj⟩ : ↥S)
          (fun b _ hbj ↦ by simp [show j ≠ b.1 from fun h ↦ hbj (Subtype.ext h.symm)])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp
      · rw [hx_zero j hj]
        exact Finset.sum_eq_zero fun b _ ↦ by simp [show j ≠ b.1 from fun h ↦ hj (h ▸ b.2)]
    rw [← hx_eq, unitSimplex_def]
    exact (convex_convexHull ℝ _).sum_mem hw_nn hw_sum fun o ho ↦
      subset_convexHull ℝ _ (hz_mem o ho)

/-- Boolean Möbius simplex coefficient `c_A(f)` so that `f(B) = ∑_A c_A(f) * simplexRank A B`. -/
def simplexCoeff {α : Type*} [Fintype α] [DecidableEq α] (f : Finset α → ℝ) (A : Finset α) : ℝ :=
  ∑ D ∈ A.powerset, (-1 : ℝ) ^ (A.card - D.card) * (f Finset.univ - f Dᶜ)

/-- Uniqueness of the signed simplex expansion of a function `f : Finset α → ℝ`. -/
theorem simplexCoeff_unique {α : Type*} [Fintype α] [DecidableEq α] {f b : Finset α → ℝ}
    (hb0 : b ∅ = 0)
    (hba : ∀ B : Finset α, ∑ C : Finset α, b C * simplexRank C B = f B) :
    b = simplexCoeff f := by
  have huniv : f Finset.univ = ∑ C : Finset α, b C := by
    rw [← hba Finset.univ]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    by_cases hC : C = ∅
    · subst hC; simp [hb0]
    · have hnd : ¬ Disjoint (Finset.univ : Finset α) C := fun hd ↦ by
        obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hC
        exact Finset.disjoint_left.mp hd (Finset.mem_univ a) ha
      simp [simplexRank_apply, hnd]
  have hsub_sum : ∀ D : Finset α, f Finset.univ - f Dᶜ = ∑ C ∈ D.powerset, b C := fun D ↦ by
    rw [huniv, ← hba Dᶜ]
    have hsplit : ∑ C : Finset α, b C =
        (∑ C ∈ D.powerset, b C) + ∑ C ∈ Finset.univ \ D.powerset, b C := by
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ _)]
    have hcompl :
        ∑ C : Finset α, b C * simplexRank C Dᶜ = ∑ C ∈ Finset.univ \ D.powerset, b C := by
      have hfilt : (Finset.univ.filter fun C : Finset α ↦ ¬ Disjoint Dᶜ C) =
          Finset.univ \ D.powerset := by
        ext C
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_powerset, not_iff_not]
        rw [Finset.disjoint_left]
        exact ⟨fun h x hx ↦ by_contra fun hxD ↦ h (Finset.mem_compl.mpr hxD) hx,
          fun h x hx hxC ↦ Finset.mem_compl.mp hx (h hxC)⟩
      rw [← hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      simp only [simplexRank_apply]; split_ifs <;> simp
    linarith
  funext A
  simp only [simplexCoeff, hsub_sum, Finset.mul_sum]
  have hrect : ∀ D ∈ A.powerset,
      ∑ C ∈ D.powerset, (-1 : ℝ) ^ (A.card - D.card) * b C =
        ∑ C ∈ A.powerset, if C ⊆ D then (-1 : ℝ) ^ (A.card - D.card) * b C else 0 := fun D hD ↦ by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext C
    simp only [Finset.mem_powerset, Finset.mem_filter]
    exact ⟨fun hCD ↦ ⟨hCD.trans (Finset.mem_powerset.mp hD), hCD⟩, And.right⟩
  rw [Finset.sum_congr rfl hrect, Finset.sum_comm]
  simp_rw [← Finset.sum_filter]
  symm
  rw [Finset.sum_eq_single A]
  · have hfA : A.powerset.filter (fun D ↦ A ⊆ D) = {A} := by
      ext D; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ Finset.Subset.antisymm h1 h2, fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩
    rw [hfA, Finset.sum_singleton, Nat.sub_self, pow_zero, one_mul]
  · intro C hCA hCne
    rw [← Finset.sum_mul]
    suffices h0 : ∑ D ∈ A.powerset.filter (fun D ↦ C ⊆ D), (-1 : ℝ) ^ (A.card - D.card) = 0 by
      rw [h0, zero_mul]
    have hCA' : C ⊆ A := Finset.mem_powerset.mp hCA
    have hne : (A \ C).Nonempty :=
      Finset.sdiff_nonempty.mpr fun h ↦ hCne (Finset.Subset.antisymm hCA' h)
    have hbij : ∑ D ∈ A.powerset.filter (fun D ↦ C ⊆ D), (-1 : ℝ) ^ (A.card - D.card) =
        ∑ E ∈ (A \ C).powerset, (-1 : ℝ) ^ E.card := by
      refine Finset.sum_bij (fun D _ ↦ A \ D) (fun D hD ↦ ?_) (fun D₁ hD₁ D₂ hD₂ hEq ↦ ?_)
        (fun E hE ↦ ?_) (fun D hD ↦ ?_)
      · rw [Finset.mem_powerset]
        exact Finset.sdiff_subset_sdiff le_rfl (Finset.mem_filter.mp hD).2
      · have h1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hD₁).1
        have h2 := Finset.mem_powerset.mp (Finset.mem_filter.mp hD₂).1
        rw [← Finset.sdiff_sdiff_eq_self h1, ← Finset.sdiff_sdiff_eq_self h2, hEq]
      · have hE' : E ⊆ A \ C := Finset.mem_powerset.mp hE
        refine ⟨A \ E, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩,
          Finset.sdiff_sdiff_eq_self (hE'.trans Finset.sdiff_subset)⟩
        intro x hx
        exact Finset.mem_sdiff.mpr ⟨hCA' hx, fun hxE ↦ (Finset.mem_sdiff.mp (hE' hxE)).2 hx⟩
      · rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1)]
    rw [hbij]
    have hbinom := Finset.sum_powerset_neg_one_pow_card (x := A \ C)
    have hne' : A \ C ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hne
    have hzero_int : (∑ x ∈ (A \ C).powerset, (-1 : ℤ) ^ x.card) = 0 := by
      simpa [hne'] using hbinom
    exact_mod_cast hzero_int
  · intro hA
    exact absurd (Finset.mem_powerset.mpr le_rfl) hA

end Simplices

/-! ### 4. Multimatroid Independence Polytopes and Complexes -/

section IndepComplex

/-- The independence polytope `IP(M(S)) ⊆ ℝ^E` for a `π`-colored set `S`. -/
def indepPolytope {E ι : Type*} {π : E → ι} (rk : ColoredFinset π → ℝ)
    (S : ColoredFinset π) : Set (E → ℝ) :=
  {x | (∀ e, 0 ≤ x e) ∧ (∀ e ∉ S.1, x e = 0) ∧
    ∀ A (hA : A ⊆ S.1), ∑ e ∈ A, x e ≤ rk ⟨A, S.isColored.subset hA⟩}

theorem mem_indepPolytope_iff {E ι : Type*} {π : E → ι} {rk : ColoredFinset π → ℝ}
    {S : ColoredFinset π} {x : E → ℝ} :
    x ∈ indepPolytope rk S ↔
      (∀ e, 0 ≤ x e) ∧ (∀ e ∉ S.1, x e = 0) ∧
        ∀ A (hA : A ⊆ S.1), ∑ e ∈ A, x e ≤ rk ⟨A, S.isColored.subset hA⟩ := Iff.rfl

theorem indepPolytope_eq_image_polymatroid {E ι : Type*} [DecidableEq E] {π : E → ι}
    (rk : ColoredFinset π → ℝ) (S : ColoredFinset π) :
    indepPolytope rk S = zeroExtendLM S.1 '' polymatroid (restrictRank rk S) := by
  ext x
  simp only [mem_indepPolytope_iff, Set.mem_image, mem_polymatroid_iff]
  constructor
  · rintro ⟨hx0, hxsupp, hxle⟩
    refine ⟨fun t : ↥S.1 ↦ x t.1, ⟨fun t ↦ hx0 t.1, fun B ↦ ?_⟩, ?_⟩
    · rw [restrictRank_apply]
      have hsub : (ColoredFinset.ofSubtype S B).1 ⊆ S.1 := ColoredFinset.ofSubtype_le S B
      have hsum : ∑ t ∈ B, x t.1 = ∑ e ∈ (ColoredFinset.ofSubtype S B).1, x e := by
        rw [ColoredFinset.coe_ofSubtype, Finset.sum_map]; rfl
      rw [hsum]
      exact hxle (ColoredFinset.ofSubtype S B).1 hsub
    · ext e
      by_cases he : e ∈ S.1
      · rw [zeroExtendLM_apply_mem _ he]
      · rw [zeroExtendLM_apply_notMem _ he, hxsupp e he]
  · rintro ⟨y, ⟨hy0, hyle⟩, rfl⟩
    refine ⟨fun e ↦ by
      by_cases he : e ∈ S.1
      · rw [zeroExtendLM_apply_mem y he]; exact hy0 ⟨e, he⟩
      · rw [zeroExtendLM_apply_notMem y he],
      fun e he ↦ zeroExtendLM_apply_notMem y he,
      fun A hA ↦ ?_⟩
    let B : Finset ↥S.1 := S.1.attach.filter fun t ↦ t.1 ∈ A
    have hBof : ColoredFinset.ofSubtype S B = ⟨A, S.isColored.subset hA⟩ := by
      ext e
      simp only [ColoredFinset.coe_ofSubtype, B, Finset.mem_map, Finset.mem_filter,
        Finset.mem_attach, true_and, Function.Embedding.coe_subtype, Subtype.exists,
        exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, heA⟩ ↦ heA, fun heA ↦ ⟨hA heA, heA⟩⟩
    have hBval : (ColoredFinset.ofSubtype S B).1 = A := congrArg ColoredFinset.val hBof
    have hsum : ∑ e ∈ A, zeroExtendLM S.1 y e = ∑ t ∈ B, y t := by
      rw [← hBval, ColoredFinset.coe_ofSubtype, Finset.sum_map]
      refine Finset.sum_congr rfl fun t _ ↦ zeroExtendLM_apply_mem y t.2
    rw [hsum]
    exact (hyle B).trans_eq (by rw [restrictRank_apply, hBof])

theorem indepPolytope_inter {E ι : Type*} [DecidableEq E] {π : E → ι}
    {rk : ColoredFinset π → ℝ} (hrk : IsRealMultimatroid π rk) (S₁ S₂ : ColoredFinset π) :
    indepPolytope rk S₁ ∩ indepPolytope rk S₂ = indepPolytope rk (S₁ ⊓ S₂) := by
  ext x
  simp only [Set.mem_inter_iff, mem_indepPolytope_iff, ColoredFinset.coe_inf, Finset.mem_inter,
    not_and_or]
  constructor
  · rintro ⟨⟨hx0, hx1, hle1⟩, ⟨_, hx2, _⟩⟩
    refine ⟨hx0, fun e he ↦ he.elim (hx1 e) (hx2 e), fun A hA ↦ ?_⟩
    exact hle1 A (hA.trans Finset.inter_subset_left)
  · rintro ⟨hx0, hxsupp, hxle⟩
    refine ⟨⟨hx0, fun e he ↦ hxsupp e (Or.inl he), fun A hA ↦ ?_⟩,
      ⟨hx0, fun e he ↦ hxsupp e (Or.inr he), fun A hA ↦ ?_⟩⟩
    · have hsum : ∑ e ∈ A, x e = ∑ e ∈ A ∩ (S₁.1 ∩ S₂.1), x e := by
        symm
        refine Finset.sum_subset Finset.inter_subset_left fun e heA henot ↦ ?_
        exact hxsupp e (by
          by_contra h
          push Not at h
          exact henot (Finset.mem_inter.mpr ⟨heA, Finset.mem_inter.mpr h⟩))
      rw [hsum]
      exact (hxle (A ∩ (S₁.1 ∩ S₂.1)) Finset.inter_subset_right).trans
        (hrk.mono (show (⟨A ∩ (S₁.1 ∩ S₂.1), _⟩ : ColoredFinset π) ≤ ⟨A, S₁.isColored.subset hA⟩
          from Finset.inter_subset_left))
    · have hsum : ∑ e ∈ A, x e = ∑ e ∈ A ∩ (S₁.1 ∩ S₂.1), x e := by
        symm
        refine Finset.sum_subset Finset.inter_subset_left fun e heA henot ↦ ?_
        exact hxsupp e (by
          by_contra h
          push Not at h
          exact henot (Finset.mem_inter.mpr ⟨heA, Finset.mem_inter.mpr h⟩))
      rw [hsum]
      exact (hxle (A ∩ (S₁.1 ∩ S₂.1)) Finset.inter_subset_right).trans
        (hrk.mono (show (⟨A ∩ (S₁.1 ∩ S₂.1), _⟩ : ColoredFinset π) ≤ ⟨A, S₂.isColored.subset hA⟩
          from Finset.inter_subset_left))

/-- The independence polytopal complex `IPC(M) = ⋃_S IP(M(S)) ⊆ ℝ^E`. -/
def indepComplex {E ι : Type*} {π : E → ι} (rk : ColoredFinset π → ℝ) : Set (E → ℝ) :=
  ⋃ S : ColoredFinset π, indepPolytope rk S

theorem mem_indepComplex_iff {E ι : Type*} {π : E → ι} {rk : ColoredFinset π → ℝ} {x : E → ℝ} :
    x ∈ indepComplex rk ↔ ∃ S : ColoredFinset π, x ∈ indepPolytope rk S :=
  Set.mem_iUnion

theorem indepComplex_eq_biUnion_isMaxColored {E ι : Type*} [Finite E] [DecidableEq E]
    {π : E → ι} (hπ : Function.Surjective π) {rk : ColoredFinset π → ℝ}
    (hrk : IsRealMultimatroid π rk) :
    indepComplex rk = ⋃ T : ColoredFinset π, ⋃ (_ : IsMaxColored π T.1), indepPolytope rk T := by
  have : Finite ι := Finite.of_surjective π hπ
  ext x
  simp only [mem_indepComplex_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨S, hxS⟩
    obtain ⟨T, hST, hTmax⟩ := S.exists_le_isMaxColored hπ
    refine ⟨T, hTmax, ?_⟩
    obtain ⟨hx0, hxsupp, hxle⟩ := (mem_indepPolytope_iff).mp hxS
    refine ⟨hx0, fun e he ↦ hxsupp e (fun h ↦ he (hST h)), fun A hA ↦ ?_⟩
    have hsum : ∑ e ∈ A, x e = ∑ e ∈ A ∩ S.1, x e := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun e heA henot ↦ ?_
      exact hxsupp e (fun h ↦ henot (Finset.mem_inter.mpr ⟨heA, h⟩))
    rw [hsum]
    exact (hxle (A ∩ S.1) Finset.inter_subset_right).trans
      (hrk.mono (show (⟨A ∩ S.1, _⟩ : ColoredFinset π) ≤ ⟨A, T.isColored.subset hA⟩
        from Finset.inter_subset_left))
  · rintro ⟨T, _, hxT⟩
    exact ⟨T, hxT⟩

end IndepComplex

/-! ### 5. Concrete Polytope Witnesses -/

section PolytopeWitnesses

/-- Witness for `crossingRank` on `Prod.snd : Bool × Fin 2 → Fin 2`:
`e_{(true,0)} + e_{(true,1)} ∈ indepComplex` and `e_{(true,0)} + e_{(false,1)} ∉ indepComplex`. -/
theorem crossingRank_indepComplex_witness :
    Pi.single (true, (0 : Fin 2)) (1 : ℝ) + Pi.single (true, (1 : Fin 2)) (1 : ℝ) ∈
        indepComplex (fun S ↦ (crossingRank S : ℝ)) ∧
      Pi.single (true, (0 : Fin 2)) (1 : ℝ) + Pi.single (false, (1 : Fin 2)) (1 : ℝ) ∉
        indepComplex (fun S ↦ (crossingRank S : ℝ)) := by
  constructor
  · let T : ColoredFinset (Prod.snd : Bool × Fin 2 → Fin 2) :=
      ⟨{(true, 0), (true, 1)}, by decide⟩
    refine mem_indepComplex_iff.mpr ⟨T, ?_⟩
    rw [mem_indepPolytope_iff]
    refine ⟨fun e ↦ ?_, fun e he ↦ ?_, fun A hA ↦ ?_⟩
    · rcases e with ⟨b, i⟩
      cases b <;> fin_cases i <;> simp
    · rcases e with ⟨b, i⟩
      cases b <;> fin_cases i <;> simp [T] at he ⊢
    · have hpow : A ∈ ({(true, (0 : Fin 2)), (true, 1)} : Finset (Bool × Fin 2)).powerset :=
        Finset.mem_powerset.mpr hA
      have hall : ∀ X ∈ ({(true, (0 : Fin 2)), (true, 1)} : Finset (Bool × Fin 2)).powerset,
          X = ∅ ∨ X = {(true, 0)} ∨ X = {(true, 1)} ∨ X = {(true, 0), (true, 1)} := by decide
      rcases hall A hpow with rfl | rfl | rfl | rfl
      · simp
      · simp [crossingRank_apply]
      · simp [crossingRank_apply]
      · rw [Finset.sum_pair (by decide)]
        simp [crossingRank_pair]
        norm_num
  · intro hx
    obtain ⟨S, hxS⟩ := mem_indepComplex_iff.mp hx
    obtain ⟨_, hxsupp, hxle⟩ := (mem_indepPolytope_iff).mp hxS
    have h0 : (true, (0 : Fin 2)) ∈ S.1 := by
      by_contra h
      have := hxsupp (true, 0) h
      simp at this
    have h1 : (false, (1 : Fin 2)) ∈ S.1 := by
      by_contra h
      have := hxsupp (false, 1) h
      simp at this
    have hsub : ({(true, (0 : Fin 2)), (false, 1)} : Finset (Bool × Fin 2)) ⊆ S.1 :=
      Finset.insert_subset_iff.mpr ⟨h0, Finset.singleton_subset_iff.mpr h1⟩
    have hle := hxle _ hsub
    rw [Finset.sum_pair (by decide)] at hle
    have hne1 : (true, (0 : Fin 2)) ≠ (false, 1) := by decide
    have hne2 : (false, (1 : Fin 2)) ≠ (true, 0) := by decide
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne1,
      Pi.single_eq_of_ne hne2, add_zero, zero_add, crossingRank_pair] at hle
    norm_num at hle

/-- Simplex-coefficient witness for the `(5, 4, 6)` polymatroid on `Fin 2`:
`c_{0} = 2`, `c_{1} = 1`, `c_{0,1} = 3`, and `P(f) = 2 Δ_{0} + 1 Δ_{1} + 3 Δ_{0,1}`. -/
theorem fiveFourSix_simplexCoeff_witness :
    let f : Finset (Fin 2) → ℝ := fun S ↦
      if S = ∅ then 0 else if S = {0} then 5 else if S = {1} then 4 else 6
    IsPolymatroidFn f ∧
      simplexCoeff f {0} = 2 ∧
      simplexCoeff f {1} = 1 ∧
      simplexCoeff f {0, 1} = 3 ∧
      polymatroid f =
        (2 : ℝ) • unitSimplex {0} + (1 : ℝ) • unitSimplex {1} + (3 : ℝ) • unitSimplex {0, 1} := by
  intro f
  have hne01_0 : ({0, 1} : Finset (Fin 2)) ≠ {0} := by decide
  have hne01_1 : ({0, 1} : Finset (Fin 2)) ≠ {1} := by decide
  have hne1_0 : ({1} : Finset (Fin 2)) ≠ {0} := by decide
  have hne0_01 : (∅ : Finset (Fin 2)) ≠ {0, 1} := by decide
  have hf_eq : ∀ B : Finset (Fin 2),
      (2 : ℝ) * simplexRank {0} B + (1 : ℝ) * simplexRank {1} B +
        (3 : ℝ) * simplexRank {0, 1} B = f B := fun B ↦ by
    have hall : ∀ X : Finset (Fin 2), X = ∅ ∨ X = {0} ∨ X = {1} ∨ X = {0, 1} := by decide
    rcases hall B with rfl | rfl | rfl | rfl <;>
      simp [f, simplexRank_apply, hne01_0, hne01_1, hne1_0] <;> norm_num
  have hpoly : IsPolymatroidFn f := by
    have h0 := isPolymatroidFn_simplexRank ({0} : Finset (Fin 2))
    have h1 := isPolymatroidFn_simplexRank ({1} : Finset (Fin 2))
    have h01 := isPolymatroidFn_simplexRank ({0, 1} : Finset (Fin 2))
    refine ⟨by simp [f], fun A B hAB ↦ ?_, ?_⟩
    · rw [← hf_eq A, ← hf_eq B]
      have m0 := h0.monotone hAB; have m1 := h1.monotone hAB; have m01 := h01.monotone hAB
      linarith
    · rw [TauCeti.isSubmodular_def]
      intro A B
      change f (A ∪ B) + f (A ∩ B) ≤ f A + f B
      rw [← hf_eq (A ∪ B), ← hf_eq (A ∩ B), ← hf_eq A, ← hf_eq B]
      have s0 := h0.submodular.apply A B
      have s1 := h1.submodular.apply A B
      have s01 := h01.submodular.apply A B
      linarith
  let b : Finset (Fin 2) → ℝ := fun C ↦
    if C = {0} then 2 else if C = {1} then 1 else if C = {0, 1} then 3 else 0
  have hb0 : b ∅ = 0 := by simp [b, hne0_01]
  have hba : ∀ B : Finset (Fin 2), ∑ C : Finset (Fin 2), b C * simplexRank C B = f B := fun B ↦ by
    have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
    rw [huniv]
    simp only [
      Finset.sum_insert (by decide : (∅ : Finset (Fin 2)) ∉ ({{0}, {1}, {0, 1}} : Finset _)),
      Finset.sum_insert (by decide : ({0} : Finset (Fin 2)) ∉ ({{1}, {0, 1}} : Finset _)),
      Finset.sum_insert (by decide : ({1} : Finset (Fin 2)) ∉ ({{0, 1}} : Finset _)),
      Finset.sum_singleton]
    have h0 : b ∅ = 0 := hb0
    have h1 : b {0} = 2 := by simp [b]
    have h2 : b {1} = 1 := by simp [b, hne1_0]
    have h3 : b {0, 1} = 3 := by simp [b, hne01_0, hne01_1]
    rw [h0, h1, h2, h3, zero_mul, zero_add, ← add_assoc, hf_eq B]
  have hcoeff := simplexCoeff_unique hb0 hba
  have hc0 : simplexCoeff f {0} = 2 := by rw [← congrFun hcoeff {0}]; simp [b]
  have hc1 : simplexCoeff f {1} = 1 := by rw [← congrFun hcoeff {1}]; simp [b, hne1_0]
  have hc01 : simplexCoeff f {0, 1} = 3 := by
    rw [← congrFun hcoeff {0, 1}]; simp [b, hne01_0, hne01_1]
  refine ⟨hpoly, hc0, hc1, hc01, ?_⟩
  rw [unitSimplex_eq_polymatroid, unitSimplex_eq_polymatroid, unitSimplex_eq_polymatroid,
    smul_polymatroid (by norm_num : (0 : ℝ) ≤ 2) (isPolymatroidFn_simplexRank {0}),
    smul_polymatroid (by norm_num : (0 : ℝ) ≤ 1) (isPolymatroidFn_simplexRank {1}),
    smul_polymatroid (by norm_num : (0 : ℝ) ≤ 3) (isPolymatroidFn_simplexRank {0, 1})]
  have hscale : ∀ (c : ℝ), 0 ≤ c → ∀ S : Finset (Fin 2),
      IsPolymatroidFn (fun B : Finset (Fin 2) ↦ c * simplexRank S B) := fun c hc S ↦ by
    have hS := isPolymatroidFn_simplexRank S
    refine ⟨by simp, fun _ _ h ↦ mul_le_mul_of_nonneg_left (hS.monotone h) hc, ?_⟩
    rw [TauCeti.isSubmodular_def]
    intro A B
    change c * simplexRank S (A ∪ B) + c * simplexRank S (A ∩ B) ≤
      c * simplexRank S A + c * simplexRank S B
    have := mul_le_mul_of_nonneg_left (hS.submodular.apply A B) hc
    linarith
  have hf0 := hscale 2 (by norm_num) {0}
  have hf1 := hscale 1 (by norm_num) {1}
  have hf01 := hscale 3 (by norm_num) {0, 1}
  have hf0_1 : IsPolymatroidFn (fun B : Finset (Fin 2) ↦
      (2 : ℝ) * simplexRank {0} B + (1 : ℝ) * simplexRank {1} B) :=
    ⟨by simp, fun _ _ h ↦ add_le_add (hf0.monotone h) (hf1.monotone h),
      hf0.submodular.add hf1.submodular⟩
  rw [polymatroid_add hf0 hf1, polymatroid_add hf0_1 hf01]
  congr 1; funext B; exact (hf_eq B).symm

end PolytopeWitnesses

end Multimatroid
