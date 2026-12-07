module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Meyerovitch, Shrey Sanadhya, Yaar
   Solomon, "Periodicity of joint co-tiles in $\mathbb{Z}^d$", arXiv:2301.11255v4,
   https://arxiv.org/abs/2301.11255 (Discrete Analysis 2024:13, DOI: 10.19086/da.125855).
   Original paper copyright (c) 2023 Tom Meyerovitch, Shrey Sanadhya, and Yaar Solomon,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11255.Defs
public import Papers.arxiv_2301_11255.Mean
public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.Algebra.Order.Chebyshev
import PaperLib.NumberTheory.Equidistribution.Polynomial

/-!
# Polynomial Maps, Bounded Polynomials, and Multivariate Weyl Equidistribution

Formalizes Definition 2.1 (discrete derivatives and polynomial maps relative to a subgroup),
Lemma 2.2 (bounded real polynomial maps are constant on cosets), Definition 2.3 (equidistribution
on $\mathbb{Z}^d$ and cosets modulo $1$), and Theorem 2.4 (multivariate Weyl equidistribution vs.
periodicity dichotomy for polynomial maps $\mathbb{Z}^d \to \mathbb{R}/\mathbb{Z}$ on cosets of
finite-index subgroups) from Tom Meyerovitch, Shrey Sanadhya, and Yaar Solomon, *Periodicity of
joint co-tiles in $\mathbb{Z}^d$* (`arXiv:2301.11255v4`, Discrete Analysis 2024:13).

## Main declarations

- `discreteDeriv`, `IsPolyMapRel`, `IsPolyMap`, `IsAnyPolyMapRel`, `isPolyMapRel_iff_foldr`.
- `isSubgroupPeriodic_of_isPolyMapRel_of_isBounded`, `const_on_cosets_of_bounded_polyMapRel`.
- `zdBoxCoset`, `IsEquidistributedZd`, `IsEquidistributedOnCoset`, `IsPeriodicOnCoset`,
  `integral_haarAddCircle_eq_intervalIntegral`, `exists_gt_one_sub_of_isEquidistributedOnCoset`.
- `weyl_equidistribution_zd`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2301.11255v4`):
- **Section 2**: Definition 2.1 (`main.tex:364-373`), Lemma 2.2 (`main.tex:377-379`),
  Definition 2.3 and Eq. (4) (`main.tex:383-395`), Theorem 2.4 (`main.tex:401-403`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_11255

open Set Function Filter

/-! ### 1. Discrete derivatives and polynomial maps (Definition 2.1) -/

section DiscreteDerivAndPoly

variable {Γ₁ Γ₂ Γ₃ : Type*} [AddCommGroup Γ₁] [AddCommGroup Γ₂] [AddCommGroup Γ₃]

/-- The discrete derivative `D_v f(w) = f(w) - f(w - v)` in direction `v : Γ₁`. -/
def discreteDeriv (v : Γ₁) (f : Γ₁ → Γ₂) (w : Γ₁) : Γ₂ := f w - f (w - v)
theorem discreteDeriv_def (v : Γ₁) (f : Γ₁ → Γ₂) :
    discreteDeriv v f = fun w ↦ f w - f (w - v) := by rfl
@[simp, grind =] theorem discreteDeriv_apply (v : Γ₁) (f : Γ₁ → Γ₂) (w : Γ₁) :
    discreteDeriv v f w = f w - f (w - v) := by rfl

theorem discreteDeriv_comm (v₁ v₂ : Γ₁) (f : Γ₁ → Γ₂) :
    discreteDeriv v₁ (discreteDeriv v₂ f) = discreteDeriv v₂ (discreteDeriv v₁ f) := by
  ext w; simp only [discreteDeriv_apply, sub_right_comm w v₁ v₂]; abel

@[simp] theorem discreteDeriv_zero (v : Γ₁) : discreteDeriv v (0 : Γ₁ → Γ₂) = 0 := by ext; simp
@[simp] theorem discreteDeriv_const (v : Γ₁) (c : Γ₂) :
    discreteDeriv v (fun _ ↦ c) = 0 := by ext; simp
@[simp] theorem discreteDeriv_add (v : Γ₁) (f g : Γ₁ → Γ₂) :
    discreteDeriv v (f + g) = discreteDeriv v f + discreteDeriv v g := by
  ext; simp only [discreteDeriv_apply, Pi.add_apply]; abel
@[simp] theorem discreteDeriv_sub (v : Γ₁) (f g : Γ₁ → Γ₂) :
    discreteDeriv v (f - g) = discreteDeriv v f - discreteDeriv v g := by
  ext; simp only [discreteDeriv_apply, Pi.sub_apply]; abel
@[simp] theorem discreteDeriv_neg (v : Γ₁) (f : Γ₁ → Γ₂) :
    discreteDeriv v (-f) = -discreteDeriv v f := by
  ext; simp only [discreteDeriv_apply, Pi.neg_apply]; abel
theorem discreteDeriv_nsmul (v : Γ₁) (n : ℕ) (f : Γ₁ → Γ₂) :
    discreteDeriv v (n • f) = n • discreteDeriv v f := by
  ext; simp [discreteDeriv_apply, smul_sub]
theorem discreteDeriv_zsmul (v : Γ₁) (k : ℤ) (f : Γ₁ → Γ₂) :
    discreteDeriv v (k • f) = k • discreteDeriv v f := by
  ext; simp [discreteDeriv_apply, smul_sub]
theorem discreteDeriv_sum {ι : Type*} (s : Finset ι) (v : Γ₁) (f : ι → Γ₁ → Γ₂) :
    discreteDeriv v (∑ i ∈ s, f i) = ∑ i ∈ s, discreteDeriv v (f i) := by
  ext; simp [discreteDeriv_apply, Finset.sum_sub_distrib]
theorem discreteDeriv_comp_addMonoidHom (φ : Γ₂ →+ Γ₃) (v : Γ₁) (f : Γ₁ → Γ₂) :
    discreteDeriv v (φ ∘ f) = φ ∘ discreteDeriv v f := by ext; simp [discreteDeriv_apply]

theorem discreteDeriv_eq_zero_iff_mem_funcStabilizer {v : Γ₁} {f : Γ₁ → Γ₂} :
    discreteDeriv v f = 0 ↔ v ∈ funcStabilizer f := by
  rw [funext_iff, mem_funcStabilizer_iff]
  refine ⟨fun h x ↦ by simpa [add_sub_cancel_right] using sub_eq_zero.mp (h (x + v)),
    fun h w ↦ by simpa [discreteDeriv_apply, sub_add_cancel] using sub_eq_zero.mpr (h (w - v))⟩

theorem funcStabilizer_le_discreteDeriv (v : Γ₁) (f : Γ₁ → Γ₂) :
    funcStabilizer f ≤ funcStabilizer (discreteDeriv v f) := fun u hu w ↦ by
  simp only [discreteDeriv_apply, add_sub_right_comm, hu w, hu (w - v)]

/-- Cocycle identity `D_{v₁ + v₂} f(w) = D_{v₁} f(w - v₂) + D_{v₂} f(w)`. -/
theorem discreteDeriv_add_dir (v₁ v₂ : Γ₁) (f : Γ₁ → Γ₂) (w : Γ₁) :
    discreteDeriv (v₁ + v₂) f w = discreteDeriv v₁ f (w - v₂) + discreteDeriv v₂ f w := by
  simp only [discreteDeriv_apply, sub_sub, add_comm v₂ v₁]; abel

theorem discreteDeriv_comp_add_const (v a : Γ₁) (f : Γ₁ → Γ₂) :
    discreteDeriv v (fun w ↦ f (w + a)) = fun w ↦ discreteDeriv v f (w + a) := by
  ext; simp [discreteDeriv_apply, add_sub_right_comm]

/-- `P : Γ₁ → Γ₂` is a **polynomial map of degree at most `r` with respect to `Γ₃`** if every
`(r + 1)`-fold discrete derivative of `P` in directions from `Γ₃` vanishes identically. -/
def IsPolyMapRel (Γ₃ : AddSubgroup Γ₁) : ℕ → (Γ₁ → Γ₂) → Prop
  | 0, P => ∀ v ∈ Γ₃, discreteDeriv v P = 0
  | r + 1, P => ∀ v ∈ Γ₃, IsPolyMapRel Γ₃ r (discreteDeriv v P)

@[simp, grind =] theorem isPolyMapRel_zero {H : AddSubgroup Γ₁} {P : Γ₁ → Γ₂} :
    IsPolyMapRel H 0 P ↔ ∀ v ∈ H, discreteDeriv v P = 0 := by exact Iff.rfl
@[simp, grind =] theorem isPolyMapRel_succ {H : AddSubgroup Γ₁} {r : ℕ} {P : Γ₁ → Γ₂} :
    IsPolyMapRel H (r + 1) P ↔ ∀ v ∈ H, IsPolyMapRel H r (discreteDeriv v P) := by exact Iff.rfl
theorem isPolyMapRel_zero_iff {H : AddSubgroup Γ₁} {P : Γ₁ → Γ₂} :
    IsPolyMapRel H 0 P ↔ IsSubgroupPeriodic H P :=
  ⟨fun h v hv ↦ discreteDeriv_eq_zero_iff_mem_funcStabilizer.mp (h v hv),
   fun h _ hv ↦ discreteDeriv_eq_zero_iff_mem_funcStabilizer.mpr (h hv)⟩

/-- `P : Γ₁ → Γ₂` is a **polynomial map of degree at most `r`** (w.r.t. `⊤`). -/
def IsPolyMap (r : ℕ) (P : Γ₁ → Γ₂) : Prop := IsPolyMapRel ⊤ r P
theorem isPolyMap_def (r : ℕ) (P : Γ₁ → Γ₂) : IsPolyMap r P = IsPolyMapRel ⊤ r P := by rfl
@[simp, grind =] theorem isPolyMap_iff {r : ℕ} {P : Γ₁ → Γ₂} :
    IsPolyMap r P ↔ IsPolyMapRel ⊤ r P := by exact Iff.rfl

/-- `P : Γ₁ → Γ₂` is a **polynomial map with respect to `Γ₃`** (of some degree `r : ℕ`). -/
def IsAnyPolyMapRel (Γ₃ : AddSubgroup Γ₁) (P : Γ₁ → Γ₂) : Prop := ∃ r : ℕ, IsPolyMapRel Γ₃ r P
theorem isAnyPolyMapRel_def (Γ₃ : AddSubgroup Γ₁) (P : Γ₁ → Γ₂) :
    IsAnyPolyMapRel Γ₃ P = ∃ r : ℕ, IsPolyMapRel Γ₃ r P := by rfl
@[simp, grind =] theorem isAnyPolyMapRel_iff {Γ₃ : AddSubgroup Γ₁} {P : Γ₁ → Γ₂} :
    IsAnyPolyMapRel Γ₃ P ↔ ∃ r : ℕ, IsPolyMapRel Γ₃ r P := by exact Iff.rfl

theorem isPolyMapRel_zero_func (H : AddSubgroup Γ₁) (r : ℕ) : IsPolyMapRel H r (0 : Γ₁ → Γ₂) := by
  induction r with
  | zero => exact fun v _ ↦ discreteDeriv_zero v
  | succ r ih => exact fun v _ ↦ by simpa only [discreteDeriv_zero] using ih

theorem isPolyMapRel_const (H : AddSubgroup Γ₁) (r : ℕ) (c : Γ₂) :
    IsPolyMapRel H r (fun _ ↦ c) := by
  cases r with
  | zero => exact fun v _ ↦ discreteDeriv_const v c
  | succ r => exact fun v _ ↦ by simpa only [discreteDeriv_const] using isPolyMapRel_zero_func H r

theorem IsPolyMapRel.mono_deg {H : AddSubgroup Γ₁} {r s : ℕ} {P : Γ₁ → Γ₂} (hrs : r ≤ s)
    (h : IsPolyMapRel H r P) : IsPolyMapRel H s P := by
  induction r generalizing s P with
  | zero => cases s with
    | zero => exact h
    | succ s => exact fun v hv ↦ by rw [h v hv]; exact isPolyMapRel_zero_func H s
  | succ r ih => cases s with
    | zero => omega
    | succ s => exact fun v hv ↦ ih (Nat.le_of_succ_le_succ hrs) (h v hv)

theorem IsPolyMapRel.anti_subgroup {H₁ H₂ : AddSubgroup Γ₁} {r : ℕ} {P : Γ₁ → Γ₂} (hle : H₁ ≤ H₂)
    (h : IsPolyMapRel H₂ r P) : IsPolyMapRel H₁ r P := by
  induction r generalizing P with
  | zero => exact fun v hv ↦ h v (hle hv)
  | succ r ih => exact fun v hv ↦ ih (h v (hle hv))

theorem IsPolyMapRel.add {H : AddSubgroup Γ₁} {r : ℕ} {P Q : Γ₁ → Γ₂} (hP : IsPolyMapRel H r P)
    (hQ : IsPolyMapRel H r Q) : IsPolyMapRel H r (P + Q) := by
  induction r generalizing P Q with
  | zero => exact fun v hv ↦ by rw [discreteDeriv_add, hP v hv, hQ v hv, add_zero]
  | succ r ih => exact fun v hv ↦ by rw [discreteDeriv_add]; exact ih (hP v hv) (hQ v hv)

theorem IsPolyMapRel.neg {H : AddSubgroup Γ₁} {r : ℕ} {P : Γ₁ → Γ₂} (hP : IsPolyMapRel H r P) :
    IsPolyMapRel H r (-P) := by
  induction r generalizing P with
  | zero => exact fun v hv ↦ by rw [discreteDeriv_neg, hP v hv, neg_zero]
  | succ r ih => exact fun v hv ↦ by rw [discreteDeriv_neg]; exact ih (hP v hv)

theorem IsPolyMapRel.sub {H : AddSubgroup Γ₁} {r : ℕ} {P Q : Γ₁ → Γ₂} (hP : IsPolyMapRel H r P)
    (hQ : IsPolyMapRel H r Q) : IsPolyMapRel H r (P - Q) := by
  rw [sub_eq_add_neg]; exact hP.add hQ.neg

theorem IsPolyMapRel.zsmul {H : AddSubgroup Γ₁} {r : ℕ} (k : ℤ) {P : Γ₁ → Γ₂}
    (hP : IsPolyMapRel H r P) : IsPolyMapRel H r (k • P) := by
  induction r generalizing P with
  | zero => exact fun v hv ↦ by rw [discreteDeriv_zsmul, hP v hv, smul_zero]
  | succ r ih => exact fun v hv ↦ by rw [discreteDeriv_zsmul]; exact ih (hP v hv)

theorem isPolyMapRel_sum {ι : Type*} (s : Finset ι) {H : AddSubgroup Γ₁} {r : ℕ}
    {P : ι → Γ₁ → Γ₂} (hP : ∀ i ∈ s, IsPolyMapRel H r (P i)) :
    IsPolyMapRel H r (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPolyMapRel_zero_func H r
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hP a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hP i (Finset.mem_insert_of_mem hi))

theorem IsPolyMapRel.comp_addMonoidHom {H : AddSubgroup Γ₁} {r : ℕ} {P : Γ₁ → Γ₂}
    (φ : Γ₂ →+ Γ₃) (hP : IsPolyMapRel H r P) : IsPolyMapRel H r (φ ∘ P) := by
  induction r generalizing P with
  | zero => exact fun v hv ↦ by rw [discreteDeriv_comp_addMonoidHom, hP v hv]; ext; simp
  | succ r ih => exact fun v hv ↦ by rw [discreteDeriv_comp_addMonoidHom]; exact ih (hP v hv)

theorem IsPolyMapRel.discreteDeriv_any {H : AddSubgroup Γ₁} {r : ℕ} {P : Γ₁ → Γ₂} (u : Γ₁)
    (hP : IsPolyMapRel H r P) : IsPolyMapRel H r (discreteDeriv u P) := by
  induction r generalizing P with
  | zero => exact fun v hv ↦ by rw [discreteDeriv_comm, hP v hv, discreteDeriv_zero]
  | succ r ih => exact fun v hv ↦ by rw [discreteDeriv_comm]; exact ih (hP v hv)

theorem IsPolyMapRel.comp_add_const {H : AddSubgroup Γ₁} {r : ℕ} {P : Γ₁ → Γ₂} (a : Γ₁)
    (hP : IsPolyMapRel H r P) : IsPolyMapRel H r (fun w ↦ P (w + a)) := by
  induction r generalizing P with
  | zero => exact fun v hv ↦ by rw [discreteDeriv_comp_add_const, hP v hv]; rfl
  | succ r ih => exact fun v hv ↦ by rw [discreteDeriv_comp_add_const]; exact ih (hP v hv)

theorem IsPolyMapRel.comp_addMonoidHom_dom {Γ₀ : Type*} [AddCommGroup Γ₀] {H₀ : AddSubgroup Γ₀}
    {H : AddSubgroup Γ₁} {r : ℕ} {P : Γ₁ → Γ₂} (φ : Γ₀ →+ Γ₁) (hφ : ∀ v ∈ H₀, φ v ∈ H)
    (hP : IsPolyMapRel H r P) : IsPolyMapRel H₀ r (fun x ↦ P (φ x)) := by
  induction r generalizing P with
  | zero => intro v hv; ext x; simpa [discreteDeriv_apply, map_sub] using
      congrFun (hP (φ v) (hφ v hv)) (φ x)
  | succ r ih =>
    intro v hv
    rw [show discreteDeriv v (fun x ↦ P (φ x)) = fun x ↦ discreteDeriv (φ v) P (φ x) from
      funext fun x ↦ by simp [discreteDeriv_apply, map_sub]]
    exact ih (hP (φ v) (hφ v hv))

private theorem discreteDeriv_foldr_comm (u : Γ₁) (l : List Γ₁) (P : Γ₁ → Γ₂) :
    discreteDeriv u (List.foldr discreteDeriv P l) =
      List.foldr discreteDeriv (discreteDeriv u P) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.foldr_cons, discreteDeriv_comm u a, ih]

/-- Equivalence of `IsPolyMapRel H r P` with vanishing of `(r + 1)`-fold `List.foldr`
discrete derivatives in directions from `H`. -/
theorem isPolyMapRel_iff_foldr {H : AddSubgroup Γ₁} {r : ℕ} {P : Γ₁ → Γ₂} :
    IsPolyMapRel H r P ↔ ∀ v : Fin (r + 1) → Γ₁, (∀ i, v i ∈ H) →
      List.foldr discreteDeriv P (List.ofFn v) = 0 := by
  induction r generalizing P with
  | zero =>
    exact ⟨fun h v hv ↦ by simpa [List.ofFn_succ] using h (v 0) (hv 0),
      fun h v hv ↦ by simpa [List.ofFn_succ] using h (fun _ ↦ v) (fun _ ↦ hv)⟩
  | succ r ih =>
    simp only [isPolyMapRel_succ, ih]
    refine ⟨fun h v hv ↦ ?_, fun h u hu v hv ↦ ?_⟩
    · rw [List.ofFn_succ, List.foldr_cons, discreteDeriv_foldr_comm]
      exact h (v 0) (hv 0) (fun i ↦ v i.succ) (fun i ↦ hv i.succ)
    · have := h (Fin.cons u v) (Fin.cases hu hv)
      rwa [List.ofFn_succ, Fin.cons_zero, List.foldr_cons, discreteDeriv_foldr_comm] at this

end DiscreteDerivAndPoly

/-! ### 2. Bounded real polynomial maps are constant on cosets (Lemma 2.2) -/

section BoundedPoly

/-- General abelian-group form: every bounded real-valued polynomial map relative to a subgroup
`L ≤ Γ` is `L`-periodic (constant on cosets of `L`). -/
theorem isSubgroupPeriodic_of_isPolyMapRel_of_isBounded {Γ : Type*} [AddCommGroup Γ]
    {L : AddSubgroup Γ} {r : ℕ} {P : Γ → ℝ} (hP : IsPolyMapRel L r P)
    (hbdd : Bornology.IsBounded (Set.range P)) : IsSubgroupPeriodic L P := by
  induction r generalizing P with
  | zero => exact isPolyMapRel_zero_iff.mp hP
  | succ r ih =>
    rw [← isPolyMapRel_zero_iff]; intro v hv; obtain ⟨M, hM⟩ := hbdd.subset_closedBall 0
    have hM' : ∀ w, |P w| ≤ M := fun w ↦ by simpa [Real.dist_eq] using hM ⟨w, rfl⟩
    have hper := ih (hP v hv) <| (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨2 * |M|, by
      rintro _ ⟨w, rfl⟩
      simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, discreteDeriv_apply]
      linarith [abs_sub (P w) (P (w - v)), hM' w, hM' (w - v), le_abs_self M]⟩
    ext w; simp only [Pi.zero_apply]; set c : ℝ := discreteDeriv v P w
    have hlin : ∀ n : ℕ, P (w + n • v) = P w + (n : ℝ) * c := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ihn =>
        have hstep : discreteDeriv v P (w + (n + 1) • v) = c := by
          simpa [c] using isSubgroupPeriodic_iff_forall.mp hper w ((n + 1) • v) (L.nsmul_mem hv _)
        rw [discreteDeriv_apply, show w + (n + 1) • v - v = w + n • v by
          rw [add_nsmul, one_nsmul]; abel] at hstep; push_cast; linarith
    by_contra hc; obtain ⟨n, hn⟩ := exists_nat_gt (2 * |M| / |c|)
    have hbound : (n : ℝ) * |c| ≤ 2 * |M| := by
      rw [show (n : ℝ) * |c| = |(n : ℝ) * c| by rw [abs_mul, Nat.abs_cast],
        show (n : ℝ) * c = P (w + n • v) - P w by linarith [hlin n]]
      linarith [abs_sub (P (w + n • v)) (P w), hM' (w + n • v), hM' w, le_abs_self M]
    linarith [(div_lt_iff₀ (abs_pos.mpr hc)).mp hn]

/-- Coset form on `ℤ^d`: every bounded real polynomial map `P : (Fin d → ℤ) → ℝ` with respect to
a subgroup `L ≤ Fin d → ℤ` is constant on each coset of `L`. -/
theorem const_on_cosets_of_bounded_polyMapRel {d : ℕ} {L : AddSubgroup (Fin d → ℤ)} {r : ℕ}
    {P : (Fin d → ℤ) → ℝ} (hP : IsPolyMapRel L r P) (hbdd : Bornology.IsBounded (Set.range P)) :
    ∀ u w : Fin d → ℤ, w - u ∈ L → P w = P u := fun u w hwu ↦ by
  have h := isSubgroupPeriodic_iff_forall.mp
    (isSubgroupPeriodic_of_isPolyMapRel_of_isBounded hP hbdd) u (w - u) hwu
  rwa [add_sub_cancel] at h

end BoundedPoly

/-! ### 3. Equidistribution and coset periodicity modulo `1` (Definition 2.3) -/

section EquidistributionDefs

/-- The intersection `(zdBox d n) ∩ (v + Γ)` of the Følner box `B_n` with a coset `v + Γ`. -/
noncomputable def zdBoxCoset {d : ℕ} (Γ : AddSubgroup (Fin d → ℤ)) (v : Fin d → ℤ) (n : ℕ) :
    Finset (Fin d → ℤ) :=
  @Finset.filter (Fin d → ℤ) (fun w ↦ w - v ∈ Γ) (Classical.decPred _) (zdBox d n)
theorem zdBoxCoset_def {d : ℕ} (Γ : AddSubgroup (Fin d → ℤ)) (v : Fin d → ℤ) (n : ℕ) :
    zdBoxCoset Γ v n =
      @Finset.filter (Fin d → ℤ) (fun w ↦ w - v ∈ Γ) (Classical.decPred _) (zdBox d n) := by rfl
@[simp, grind =] theorem mem_zdBoxCoset_iff {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)}
    {v w : Fin d → ℤ} {n : ℕ} : w ∈ zdBoxCoset Γ v n ↔ w ∈ zdBox d n ∧ w - v ∈ Γ :=
  @Finset.mem_filter _ (fun w ↦ w - v ∈ Γ) (Classical.decPred _) (zdBox d n) w
@[simp] theorem zdBoxCoset_top {d : ℕ} (v : Fin d → ℤ) (n : ℕ) :
    zdBoxCoset ⊤ v n = zdBox d n := by ext; simp

/-- A function `f : (Fin d → ℤ) → UnitAddCircle` is **equidistributed in `ℝ / ℤ`** on `ℤ^d`. -/
def IsEquidistributedZd {d : ℕ} (f : (Fin d → ℤ) → UnitAddCircle) : Prop :=
  ∀ g : C(UnitAddCircle, ℝ), Filter.Tendsto
    (fun n : ℕ ↦ ((zdBox d n).card : ℝ)⁻¹ * ∑ v ∈ zdBox d n, g (f v))
    Filter.atTop (nhds (∫ t : UnitAddCircle, g t ∂AddCircle.haarAddCircle))
theorem isEquidistributedZd_def {d : ℕ} (f : (Fin d → ℤ) → UnitAddCircle) :
    IsEquidistributedZd f = ∀ g : C(UnitAddCircle, ℝ), Filter.Tendsto
      (fun n : ℕ ↦ ((zdBox d n).card : ℝ)⁻¹ * ∑ v ∈ zdBox d n, g (f v))
      Filter.atTop (nhds (∫ t : UnitAddCircle, g t ∂AddCircle.haarAddCircle)) := by rfl
@[simp, grind =] theorem isEquidistributedZd_iff {d : ℕ} {f : (Fin d → ℤ) → UnitAddCircle} :
    IsEquidistributedZd f ↔ ∀ g : C(UnitAddCircle, ℝ), Filter.Tendsto
      (fun n : ℕ ↦ ((zdBox d n).card : ℝ)⁻¹ * ∑ v ∈ zdBox d n, g (f v))
      Filter.atTop (nhds (∫ t : UnitAddCircle, g t ∂AddCircle.haarAddCircle)) := by exact Iff.rfl

/-- Bridge between Haar integration on `UnitAddCircle` and interval integration on `[0, 1]`. -/
theorem integral_haarAddCircle_eq_intervalIntegral (g : C(UnitAddCircle, ℝ)) :
    (∫ t : UnitAddCircle, g t ∂AddCircle.haarAddCircle) =
      ∫ x in (0 : ℝ)..1, g (x : UnitAddCircle) := by
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul,
    ← UnitAddCircle.intervalIntegral_preimage 0, zero_add]

/-- A function `f : (Fin d → ℤ) → UnitAddCircle` is **equidistributed on the coset `v + Γ`**. -/
def IsEquidistributedOnCoset {d : ℕ} (Γ : AddSubgroup (Fin d → ℤ)) (v : Fin d → ℤ)
    (f : (Fin d → ℤ) → UnitAddCircle) : Prop :=
  ∀ g : C(UnitAddCircle, ℝ), Filter.Tendsto
    (fun n : ℕ ↦ ((zdBoxCoset Γ v n).card : ℝ)⁻¹ * ∑ w ∈ zdBoxCoset Γ v n, g (f w))
    Filter.atTop (nhds (∫ t : UnitAddCircle, g t ∂AddCircle.haarAddCircle))
theorem isEquidistributedOnCoset_def {d : ℕ} (Γ : AddSubgroup (Fin d → ℤ)) (v : Fin d → ℤ)
    (f : (Fin d → ℤ) → UnitAddCircle) :
    IsEquidistributedOnCoset Γ v f = ∀ g : C(UnitAddCircle, ℝ), Filter.Tendsto
      (fun n : ℕ ↦ ((zdBoxCoset Γ v n).card : ℝ)⁻¹ * ∑ w ∈ zdBoxCoset Γ v n, g (f w))
      Filter.atTop (nhds (∫ t : UnitAddCircle, g t ∂AddCircle.haarAddCircle)) := by rfl
@[simp, grind =] theorem isEquidistributedOnCoset_iff {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)}
    {v : Fin d → ℤ} {f : (Fin d → ℤ) → UnitAddCircle} :
    IsEquidistributedOnCoset Γ v f ↔ ∀ g : C(UnitAddCircle, ℝ), Filter.Tendsto
      (fun n : ℕ ↦ ((zdBoxCoset Γ v n).card : ℝ)⁻¹ * ∑ w ∈ zdBoxCoset Γ v n, g (f w))
      Filter.atTop (nhds (∫ t : UnitAddCircle, g t ∂AddCircle.haarAddCircle)) := by
  exact Iff.rfl

theorem isEquidistributedOnCoset_top_iff {d : ℕ} (v : Fin d → ℤ)
    (f : (Fin d → ℤ) → UnitAddCircle) :
    IsEquidistributedOnCoset ⊤ v f ↔ IsEquidistributedZd f := by
  simp [isEquidistributedOnCoset_iff, isEquidistributedZd_iff]

/-- A function `f : (Fin d → ℤ) → α` is **periodic on the coset `v + Γ`** if it is stabilized on
`v + Γ` by some finite-index subgroup `L ≤ Γ`. -/
def IsPeriodicOnCoset {d : ℕ} (Γ : AddSubgroup (Fin d → ℤ)) (v : Fin d → ℤ) {α : Type*}
    (f : (Fin d → ℤ) → α) : Prop :=
  ∃ L : AddSubgroup (Fin d → ℤ), L ≤ Γ ∧ L.FiniteIndex ∧
    ∀ w : Fin d → ℤ, w - v ∈ Γ → ∀ l ∈ L, f (w + l) = f w
theorem isPeriodicOnCoset_def {d : ℕ} (Γ : AddSubgroup (Fin d → ℤ)) (v : Fin d → ℤ) {α : Type*}
    (f : (Fin d → ℤ) → α) :
    IsPeriodicOnCoset Γ v f = ∃ L : AddSubgroup (Fin d → ℤ), L ≤ Γ ∧ L.FiniteIndex ∧
      ∀ w : Fin d → ℤ, w - v ∈ Γ → ∀ l ∈ L, f (w + l) = f w := by rfl
@[simp, grind =] theorem isPeriodicOnCoset_iff {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)}
    {v : Fin d → ℤ} {α : Type*} {f : (Fin d → ℤ) → α} :
    IsPeriodicOnCoset Γ v f ↔ ∃ L : AddSubgroup (Fin d → ℤ), L ≤ Γ ∧ L.FiniteIndex ∧
      ∀ w : Fin d → ℤ, w - v ∈ Γ → ∀ l ∈ L, f (w + l) = f w := by exact Iff.rfl

/-- If `g : (Fin d → ℤ) → ℝ` takes values in `[0, 1)` on `v + Γ` and is equidistributed modulo
`1` on `v + Γ`, then for every `ε ∈ (0, 1)` there exists `w ∈ v + Γ` with `1 - ε < g w`. -/
theorem exists_gt_one_sub_of_isEquidistributedOnCoset {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)}
    {v : Fin d → ℤ} {g : (Fin d → ℤ) → ℝ} (hg : ∀ w, w - v ∈ Γ → 0 ≤ g w ∧ g w < 1)
    (heq : IsEquidistributedOnCoset Γ v (fun w ↦ (g w : UnitAddCircle))) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) : ∃ w : Fin d → ℤ, w - v ∈ Γ ∧ 1 - ε < g w := by
  by_contra hall; push Not at hall
  let ψ : ℝ → ℝ := fun y ↦ max 0 (ε / 4 - Real.distInt (y - (1 - ε / 2)))
  have hψ_cont : Continuous ψ := by unfold ψ; fun_prop
  have hψ_per : Function.Periodic ψ 1 := fun y ↦ by
    simp only [ψ, show y + 1 - (1 - ε / 2) = (y - (1 - ε / 2)) + ((1 : ℤ) : ℝ) by push_cast; ring,
      Real.distInt_add_intCast]
  let φ : C(UnitAddCircle, ℝ) := ⟨hψ_per.lift, continuous_coinduced_dom.mpr hψ_cont⟩
  have hφ_zero : ∀ w, w - v ∈ Γ → φ (g w : UnitAddCircle) = 0 := fun w hw ↦ by
    change ψ (g w) = 0; have hgw0 := (hg w hw).1; have hgw1 := hall w hw
    obtain ⟨k, hk⟩ := Real.exists_int_distInt_eq (g w - (1 - ε / 2))
    have hge : ε / 2 ≤ Real.distInt (g w - (1 - ε / 2)) := by
      rw [hk]; rcases le_or_gt k (-1) with hk1 | hk1
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast hk1
        exact (by linarith : ε / 2 ≤ g w - (1 - ε / 2) - (k : ℝ)).trans (le_abs_self _)
      · have : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ k)
        exact (by linarith : ε / 2 ≤ -(g w - (1 - ε / 2) - (k : ℝ))).trans (neg_le_abs _)
    exact max_eq_left (by linarith)
  have hint_eq : (∫ x in (0 : ℝ)..1, ψ x) = 0 := by
    change (∫ x in (0 : ℝ)..1, φ (x : UnitAddCircle)) = 0
    rw [← integral_haarAddCircle_eq_intervalIntegral φ]
    exact tendsto_nhds_unique (heq φ) <| tendsto_const_nhds.congr fun n ↦ by
      rw [Finset.sum_eq_zero fun w hw ↦ hφ_zero w (mem_zdBoxCoset_iff.mp hw).2, mul_zero]
  have hint_pos : 0 < ∫ x in (0 : ℝ)..1, ψ x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hψ_cont.intervalIntegrable 0 (1 - 3 * ε / 8))
        (hψ_cont.intervalIntegrable (1 - 3 * ε / 8) 1),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hψ_cont.intervalIntegrable 0 (1 - 5 * ε / 8))
        (hψ_cont.intervalIntegrable (1 - 5 * ε / 8) (1 - 3 * ε / 8))]
    have h1 : 0 ≤ ∫ x in (0 : ℝ)..(1 - 5 * ε / 8), ψ x :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ le_max_left 0 _
    have h3 : 0 ≤ ∫ x in (1 - 3 * ε / 8)..(1 : ℝ), ψ x :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ le_max_left 0 _
    have h2 : (ε / 8) * (ε / 4) ≤ ∫ x in (1 - 5 * ε / 8)..(1 - 3 * ε / 8), ψ x := by
      rw [show (ε / 8) * (ε / 4) = ∫ _ in (1 - 5 * ε / 8)..(1 - 3 * ε / 8), (ε / 8 : ℝ) by
        simp; ring]
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hψ_cont.intervalIntegrable _ _) fun x hx ↦ le_trans ?_ (le_max_right 0 _)
      linarith [(Real.distInt_le_abs (x - (1 - ε / 2))).trans
        ((abs_le (b := ε / 8)).mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)]
    nlinarith
  exact hint_pos.ne' hint_eq

end EquidistributionDefs

/-! ### 4. Abstract Weyl criterion, Fourier characters, and van der Corput differencing -/

section WeylEngine

private lemma tendsto_two_mul_add_one :
    Filter.Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) + 1) Filter.atTop Filter.atTop :=
  (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds

private lemma pi_nsmul_apply {d : ℕ} (M : ℕ) (y : Fin d → ℤ) (j : Fin d) :
    (M • y) j = (M : ℤ) * y j := by rw [Pi.smul_apply, nsmul_eq_mul]

private lemma fourier_coe_eq_stdExp (k : ℤ) (x : ℝ) :
    @fourier (1 : ℝ) k (x : UnitAddCircle) = CircleMethod.stdExp ((k : ℝ) * x) := by
  rw [fourier_coe_apply, CircleMethod.stdExp_def]; congr 1; push_cast; ring

private lemma fourier_add_apply (h : ℤ) (a b : UnitAddCircle) :
    @fourier (1 : ℝ) h (a + b) = @fourier (1 : ℝ) h a * @fourier (1 : ℝ) h b := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective b
  rw [← QuotientAddGroup.mk_add, fourier_coe_eq_stdExp, fourier_coe_eq_stdExp,
    fourier_coe_eq_stdExp, ← CircleMethod.stdExp_add]; congr 1; ring

private lemma fourier_sub_apply (h : ℤ) (a b : UnitAddCircle) :
    @fourier (1 : ℝ) h (a - b) = @fourier (1 : ℝ) h a * star (@fourier (1 : ℝ) h b) := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective b
  rw [← QuotientAddGroup.mk_sub, fourier_coe_eq_stdExp, fourier_coe_eq_stdExp,
    fourier_coe_eq_stdExp, CircleMethod.star_stdExp, ← CircleMethod.stdExp_add]; congr 1; ring

private lemma fourier_norm (h : ℤ) (a : UnitAddCircle) : ‖@fourier (1 : ℝ) h a‖ = 1 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
  rw [fourier_coe_eq_stdExp, CircleMethod.norm_stdExp]

private lemma norm_sum_sub_sum_le_card_sdiff {α : Type*} [DecidableEq α] (S₁ S₂ : Finset α)
    (f : α → ℂ) (hf : ∀ x, ‖f x‖ = 1) :
    ‖(∑ x ∈ S₁, f x) - ∑ x ∈ S₂, f x‖ ≤ ((S₁ \ S₂).card : ℝ) + ((S₂ \ S₁).card : ℝ) := by
  have h1 := (Finset.sum_sdiff (s₁ := S₁ ∩ S₂) (f := f) Finset.inter_subset_left).symm
  have h2 := (Finset.sum_sdiff (s₁ := S₁ ∩ S₂) (f := f) Finset.inter_subset_right).symm
  rw [Finset.sdiff_inter_self_left] at h1; rw [Finset.sdiff_inter_self_right] at h2
  rw [show (∑ x ∈ S₁, f x) - ∑ x ∈ S₂, f x =
    (∑ x ∈ S₁ \ S₂, f x) - ∑ x ∈ S₂ \ S₁, f x by rw [h1, h2]; abel]
  exact (norm_sub_le _ _).trans <| add_le_add
    ((norm_sum_le _ _).trans_eq (by simp [hf])) ((norm_sum_le _ _).trans_eq (by simp [hf]))

private lemma fourier_ne_one_of_inf_order {h : ℤ} (hh : h ≠ 0) {α : UnitAddCircle}
    (hinf : ∀ m : ℕ, 1 ≤ m → m • α ≠ 0) : @fourier (1 : ℝ) h α ≠ 1 := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective α; intro heq
  rw [fourier_coe_eq_stdExp] at heq
  obtain ⟨k, hk⟩ := Real.distInt_eq_zero_iff.mp <| le_antisymm (by
    have := CircleMethod.four_mul_distInt_le_norm_stdExp_sub_one ((h : ℝ) * t)
    rw [heq, sub_self, norm_zero] at this; linarith) (Real.distInt_nonneg _)
  have hht : h • (t : UnitAddCircle) = 0 := by
    rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, hk, QuotientAddGroup.eq_zero_iff]
    exact ⟨k, by simp⟩
  exact hinf h.natAbs (Int.natAbs_pos.mpr hh) <| by
    rcases le_or_gt 0 h with h0 | h0
    · rwa [← natCast_zsmul, Int.natAbs_of_nonneg h0]
    · rw [← natCast_zsmul, show (h.natAbs : ℤ) = -h by omega, neg_smul, hht, neg_zero]

private lemma tendsto_avg_of_tendsto_fourier {α : Type*} (S : ℕ → Finset α)
    (hne : ∀ᶠ n in Filter.atTop, (S n).Nonempty) (f : α → UnitAddCircle)
    (hWeyl : ∀ h : ℤ, h ≠ 0 → Filter.Tendsto
      (fun n : ℕ ↦ ((S n).card : ℂ)⁻¹ * ∑ w ∈ S n, @fourier (1 : ℝ) h (f w))
      Filter.atTop (nhds 0)) (g : C(UnitAddCircle, ℝ)) :
    Filter.Tendsto (fun n : ℕ ↦ ((S n).card : ℝ)⁻¹ * ∑ w ∈ S n, g (f w))
      Filter.atTop (nhds (∫ t : UnitAddCircle, g t ∂AddCircle.haarAddCircle)) := by
  let disc (F : C(UnitAddCircle, ℂ)) (n : ℕ) : ℝ :=
    ‖((S n).card : ℂ)⁻¹ * (∑ w ∈ S n, F (f w)) -
      ∫ t : UnitAddCircle, F t ∂AddCircle.haarAddCircle‖
  have hle2 (F : C(UnitAddCircle, ℂ)) (n : ℕ) : disc F n ≤ 2 * ‖F‖ := by
    have h1 : ‖((S n).card : ℂ)⁻¹ * ∑ w ∈ S n, F (f w)‖ ≤ ‖F‖ := by
      rcases (S n).eq_empty_or_nonempty with hemp | hpos
      · simp [hemp]
      · rw [norm_mul, norm_inv, Complex.norm_natCast,
          inv_mul_le_iff₀ (Nat.cast_pos.mpr hpos.card_pos)]
        exact (norm_sum_le _ _).trans
          ((Finset.sum_le_sum fun _ _ ↦ F.norm_coe_le_norm _).trans_eq (by simp))
    have h2 : ‖∫ t : UnitAddCircle, F t ∂AddCircle.haarAddCircle‖ ≤ ‖F‖ :=
      (MeasureTheory.norm_integral_le_integral_norm _).trans
        ((MeasureTheory.integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (MeasureTheory.integrable_const _)
          (Eventually.of_forall fun t ↦ F.norm_coe_le_norm t)).trans_eq (by simp))
    linarith [norm_sub_le (((S n).card : ℂ)⁻¹ * ∑ w ∈ S n, F (f w))
      (∫ t : UnitAddCircle, F t ∂AddCircle.haarAddCircle)]
  have hadd (F₁ F₂ : C(UnitAddCircle, ℂ)) (n : ℕ) : disc (F₁ + F₂) n ≤ disc F₁ n + disc F₂ n := by
    have hi (φ : C(UnitAddCircle, ℂ)) : MeasureTheory.Integrable φ AddCircle.haarAddCircle :=
      φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace φ)
    dsimp only [disc]
    change ‖((S n).card : ℂ)⁻¹ * (∑ w ∈ S n, (F₁ (f w) + F₂ (f w))) -
      ∫ t : UnitAddCircle, (F₁ t + F₂ t) ∂AddCircle.haarAddCircle‖ ≤ _
    rw [MeasureTheory.integral_add (hi F₁) (hi F₂), Finset.sum_add_distrib, mul_add,
      add_sub_add_comm]; exact norm_add_le _ _
  have hspan : ∀ {F : C(UnitAddCircle, ℂ)},
      F ∈ Submodule.span ℂ (Set.range (@fourier (1 : ℝ))) →
      Filter.Tendsto (disc F) Filter.atTop (nhds 0) := fun {F} hF ↦ by
    refine Submodule.span_induction ?_ (by simp [disc]) (fun F₁ F₂ _ _ ih₁ ih₂ ↦
      squeeze_zero (fun _ ↦ norm_nonneg _) (hadd F₁ F₂) (by simpa using ih₁.add ih₂)) ?_ hF
    · rintro _ ⟨k, rfl⟩; rcases eq_or_ne k 0 with rfl | hk
      · refine tendsto_const_nhds.congr' ?_; filter_upwards [hne] with n hn
        simp [disc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.card_pos.ne' : ((S n).card : ℂ) ≠ 0)]
      · have h0 : (∫ t : UnitAddCircle, @fourier (1 : ℝ) k t ∂AddCircle.haarAddCircle) = 0 := by
          simpa [fourierCoeff, fourier_zero, neg_eq_zero, hk] using
            congr_fun (fourierCoeff_fourier (T := (1 : ℝ)) 0) (-k)
        simp_rw [disc, h0, sub_zero]; exact tendsto_zero_iff_norm_tendsto_zero.mp (hWeyl k hk)
    · intro c F₁ _ ih₁
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using ih₁.const_mul ‖c‖)
      have hint : (∫ t : UnitAddCircle, (c • F₁) t ∂AddCircle.haarAddCircle) =
          c * ∫ t : UnitAddCircle, F₁ t ∂AddCircle.haarAddCircle := by
        simpa [smul_eq_mul] using MeasureTheory.integral_const_mul c F₁
      dsimp only [disc]; rw [hint]
      simp only [ContinuousMap.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [← mul_assoc, mul_comm ((S n).card : ℂ)⁻¹ c, mul_assoc, ← mul_sub, norm_mul]
  let gC : C(UnitAddCircle, ℂ) := ⟨fun t ↦ (g t : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
  have hgC_lim : Filter.Tendsto (disc gC) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hmem : gC ∈ closure (Submodule.span ℂ (Set.range (@fourier (1 : ℝ))) :
        Set C(UnitAddCircle, ℂ)) := by
      rw [← Submodule.topologicalClosure_coe, span_fourier_closure_eq_top]; trivial
    obtain ⟨F, hF, hFg⟩ := Metric.mem_closure_iff.mp hmem (ε / 4) (by positivity)
    rw [dist_eq_norm] at hFg
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hspan hF) (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have htri : disc gC n ≤ 2 * ‖gC - F‖ + disc F n := by
      conv_lhs => rw [← sub_add_cancel gC F]
      exact (hadd (gC - F) F n).trans (add_le_add (hle2 (gC - F) n) le_rfl)
    have hNn := hN n hn; rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hNn
    linarith
  rw [tendsto_iff_dist_tendsto_zero]; refine hgC_lim.congr fun n ↦ ?_
  have hint : (∫ t : UnitAddCircle, gC t ∂AddCircle.haarAddCircle) =
      ((∫ t : UnitAddCircle, g t ∂AddCircle.haarAddCircle : ℝ) : ℂ) := integral_ofReal
  dsimp only [disc, gC]; rw [hint, Real.dist_eq]
  simp only [ContinuousMap.coe_mk, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    ← Complex.ofReal_sum, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]

/-- Multivariate van der Corput differencing along coordinate `j₀` on `zdBox d n`. -/
private lemma tendsto_fourier_zdBox_of_diff {d : ℕ} (Q : (Fin d → ℤ) → UnitAddCircle) (h : ℤ)
    (j₀ : Fin d) (hdiff : ∀ t : ℕ, 1 ≤ t → Filter.Tendsto (fun n : ℕ ↦ ((zdBox d n).card : ℂ)⁻¹ *
      ∑ x ∈ zdBox d n, @fourier (1 : ℝ) h (Q (x + Pi.single j₀ (t : ℤ)) - Q x))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n : ℕ ↦ ((zdBox d n).card : ℂ)⁻¹ *
      ∑ x ∈ zdBox d n, @fourier (1 : ℝ) h (Q x)) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]; intro ε hε
  obtain ⟨H, hH_gt⟩ := exists_nat_gt (4 / ε ^ 2)
  have hH1 : 1 ≤ H := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    subst h0; linarith [hH_gt, show 0 < 4 / ε ^ 2 by positivity]
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH1
  have h1H : 1 / (H : ℝ) < ε ^ 2 / 4 := by
    rw [div_lt_iff₀ hHpos]; nlinarith [(div_lt_iff₀ (sq_pos_of_pos hε)).mp hH_gt]
  set A : ℕ → ℕ → ℝ := fun t n ↦ ‖((zdBox d n).card : ℂ)⁻¹ *
    ∑ x ∈ zdBox d n, @fourier (1 : ℝ) h (Q (x + Pi.single j₀ (t : ℤ)) - Q x)‖
  set U : ℕ → ℝ := fun n ↦ ((2 * (n : ℝ) + 1) + H) / (2 * (n : ℝ) + 1) *
    (1 / (H : ℝ) + 2 * (H : ℝ) / (2 * (n : ℝ) + 1) +
      (2 / (H : ℝ)) * ∑ t ∈ Finset.Icc 1 (H - 1), A t n)
  have hU_lim : Filter.Tendsto U Filter.atTop (nhds (1 / (H : ℝ))) := by
    have hrat : Filter.Tendsto (fun n : ℕ ↦ ((2 * (n : ℝ) + 1) + H) / (2 * (n : ℝ) + 1))
        Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) + (H : ℝ) / (2 * (n : ℝ) + 1))
          Filter.atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (H : ℝ))).div_atTop tendsto_two_mul_add_one)
      exact h1.congr fun n ↦ by
        have hne : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne]
    have hsum : Filter.Tendsto (fun n : ℕ ↦ ∑ t ∈ Finset.Icc 1 (H - 1), A t n)
        Filter.atTop (nhds 0) := by
      rw [show (0 : ℝ) = ∑ _ ∈ Finset.Icc 1 (H - 1), (0 : ℝ) by simp]
      exact tendsto_finsetSum _ fun t ht ↦
        tendsto_zero_iff_norm_tendsto_zero.mp (hdiff t (Finset.mem_Icc.mp ht).1)
    have hinner := ((tendsto_const_nhds (x := 1 / (H : ℝ))).add
      ((tendsto_const_nhds (x := 2 * (H : ℝ))).div_atTop tendsto_two_mul_add_one)).add
        (hsum.const_mul (2 / (H : ℝ)))
    simp only [mul_zero, add_zero] at hinner; simpa only [one_mul] using hrat.mul hinner
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hU_lim (ε ^ 2 / 4 - 1 / (H : ℝ)) (sub_pos.mpr h1H)
  refine ⟨N₀, fun n hn ↦ ?_⟩; rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hUN : U n < ε ^ 2 / 4 := by
    have := hN₀ n hn; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
  set N : ℕ := 2 * n + 1; have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  let restBox : Finset ({j : Fin d // j ≠ j₀} → ℤ) :=
    Fintype.piFinset fun _ ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)
  have hrest_card : restBox.card = N ^ (d - 1) := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_unique, Int.card_Icc]; congr 1; omega
  have hrest_pos : (0 : ℝ) < (restBox.card : ℝ) := by rw [hrest_card]; positivity
  let mkVec (y : {j : Fin d // j ≠ j₀} → ℤ) (k : ℕ) : Fin d → ℤ := fun j ↦
    if hj : j = j₀ then (k : ℤ) - ((n : ℤ) + 1) else y ⟨j, hj⟩
  have hbox_sum : ∀ g : (Fin d → ℤ) → ℂ,
      (∑ x ∈ zdBox d n, g x) = ∑ y ∈ restBox, ∑ k ∈ Finset.Icc 1 N, g (mkVec y k) := fun g ↦ by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun x _ ↦ (fun j : {j : Fin d // j ≠ j₀} ↦ x j.1, (x j₀ + n + 1).toNat))
      (fun x hx ↦ by
        rw [mem_zdBox_iff] at hx; rw [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc]
        exact ⟨fun j ↦ Finset.mem_Icc.mpr (hx j.1),
          by have := hx j₀; omega, by have := hx j₀; omega⟩)
      (fun x₁ hx₁ x₂ hx₂ heq ↦ by
        rw [mem_zdBox_iff] at hx₁ hx₂; rcases Prod.mk.inj heq with ⟨h1, h2⟩; ext j
        by_cases hj : j = j₀
        · subst hj; have := hx₁ j; have := hx₂ j; omega
        · exact congrFun h1 ⟨j, hj⟩)
      (fun p hp ↦ by
        rw [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc] at hp
        refine ⟨mkVec p.1 p.2, mem_zdBox_iff.mpr fun j ↦ ?_,
          Prod.ext (funext fun j ↦ by simp [mkVec, j.2]) (by simp only [mkVec, ↓reduceDIte]; omega)⟩
        dsimp only [mkVec]; split_ifs with hj
        · omega
        · exact Finset.mem_Icc.mp (hp.1 ⟨j, hj⟩))
      fun x hx ↦ by
        rw [mem_zdBox_iff] at hx; congr 1; ext j; dsimp only [mkVec]
        split_ifs with hj
        · subst hj; have := hx j; omega
        · rfl
  have hcard_prod : ((zdBox d n).card : ℝ) = (restBox.card : ℝ) * (N : ℝ) := by
    have hd1 : 1 ≤ d := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 j₀
    rw [card_zdBox, hrest_card]; norm_cast; rw [← pow_succ, Nat.sub_add_cancel hd1]
  let z (y : {j : Fin d // j ≠ j₀} → ℤ) (k : ℕ) : ℂ := @fourier (1 : ℝ) h (Q (mkVec y k))
  let C (y : {j : Fin d // j ≠ j₀} → ℤ) (t : ℕ) : ℝ :=
    (∑ k ∈ Finset.Icc 1 (N - t), z y (k + t) * star (z y k)).re
  have hcs : ‖((zdBox d n).card : ℂ)⁻¹ * ∑ x ∈ zdBox d n, @fourier (1 : ℝ) h (Q x)‖ ^ 2 ≤
      (restBox.card : ℝ)⁻¹ * ∑ y ∈ restBox, ‖(N : ℂ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, z y k‖ ^ 2 := by
    rw [hbox_sum, norm_mul, norm_inv, Complex.norm_natCast, hcard_prod, mul_pow]
    have hstep := (pow_le_pow_left₀ (norm_nonneg _)
        (norm_sum_le restBox fun y ↦ ∑ k ∈ Finset.Icc 1 N, z y k) 2).trans
      (sq_sum_le_card_mul_sum_sq (s := restBox) (f := fun y ↦ ‖∑ k ∈ Finset.Icc 1 N, z y k‖))
    simp_rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hstep (sq_nonneg _)).trans_eq
      (by field_simp [hrest_pos.ne', hNpos.ne'])
  have hvdc : ∀ y ∈ restBox, ‖(N : ℂ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, z y k‖ ^ 2 ≤
      ((N + H - 1 : ℝ) / ((N : ℝ) ^ 2 * (H : ℝ) ^ 2)) *
        ((H : ℝ) * (N : ℝ) + 2 * ∑ t ∈ Finset.Icc 1 (H - 1), ((H - t : ℕ) : ℝ) * C y t) := by
    intro y _
    have h1 := Real.sq_norm_avg_shift_le_re_sum (z := z y) (fun _ ↦ (fourier_norm _ _).le) hN1 hH1 0
    simp only [Nat.add_zero] at h1; refine h1.trans_eq ?_; congr 3
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left _ _)) fun t ht hnot ↦ ?_
    rw [Finset.mem_Icc] at ht hnot; simp [show N - t = 0 by omega]
  have hcorr : ∀ t ∈ Finset.Icc 1 (H - 1),
      (restBox.card : ℝ)⁻¹ * ∑ y ∈ restBox, C y t ≤ (t : ℝ) + (N : ℝ) * A t n := fun t _ ↦ by
    have hsub : Finset.Icc 1 (N - t) ⊆ Finset.Icc 1 N :=
      Finset.Icc_subset_Icc_right (Nat.sub_le N t)
    have hrem : ‖∑ y ∈ restBox, ∑ k ∈ Finset.Icc 1 N \ Finset.Icc 1 (N - t),
          z y (k + t) * star (z y k)‖ ≤ (restBox.card : ℝ) * (t : ℝ) := by
      have hy_le : ∀ y ∈ restBox, ‖∑ k ∈ Finset.Icc 1 N \ Finset.Icc 1 (N - t),
          z y (k + t) * star (z y k)‖ ≤ (t : ℝ) := fun y _ ↦ by
        refine (norm_sum_le _ _).trans ?_
        have h1 : (∑ k ∈ Finset.Icc 1 N \ Finset.Icc 1 (N - t), ‖z y (k + t) * star (z y k)‖) =
            ((Finset.Icc 1 N \ Finset.Icc 1 (N - t)).card : ℝ) := by
          rw [Finset.sum_congr rfl fun k _ ↦ by
            rw [norm_mul, norm_star, fourier_norm, fourier_norm, mul_one],
            Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [h1, Finset.card_sdiff_of_subset hsub, Nat.card_Icc, Nat.card_Icc]
        exact_mod_cast (by omega : (N + 1 - 1) - (N - t + 1 - 1) ≤ t)
      exact (norm_sum_le _ _).trans
        ((Finset.sum_le_sum hy_le).trans_eq (by simp))
    have hfull : ‖∑ y ∈ restBox, ∑ k ∈ Finset.Icc 1 N, z y (k + t) * star (z y k)‖ =
        (restBox.card : ℝ) * (N : ℝ) * A t n := by
      have hpeq : ∀ y k, z y (k + t) * star (z y k) =
          @fourier (1 : ℝ) h (Q (mkVec y k + Pi.single j₀ (t : ℤ)) - Q (mkVec y k)) := fun y k ↦ by
        dsimp only [z]; rw [← fourier_sub_apply]
        rw [show mkVec y (k + t) = mkVec y k + Pi.single j₀ (t : ℤ) by
          ext j; dsimp only [mkVec]; split_ifs with hj
          · subst hj; simp [Pi.add_apply]; omega
          · simp [Pi.add_apply, hj]]
      have hs : (∑ y ∈ restBox, ∑ k ∈ Finset.Icc 1 N, z y (k + t) * star (z y k)) =
          ∑ x ∈ zdBox d n, @fourier (1 : ℝ) h (Q (x + Pi.single j₀ (t : ℤ)) - Q x) := by
        rw [hbox_sum fun x ↦
          @fourier (1 : ℝ) h (Q (x + Pi.single (M := fun _ : Fin d ↦ ℤ) j₀ (t : ℤ)) - Q x)]
        exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun k _ ↦ hpeq y k
      rw [hs]; dsimp only [A]; rw [norm_mul, norm_inv, Complex.norm_natCast, hcard_prod]
      field_simp [hrest_pos.ne', hNpos.ne']
    rw [inv_mul_le_iff₀ hrest_pos]; dsimp only [C]; rw [← Complex.re_sum]
    have hdiff_s : (∑ y ∈ restBox, ∑ k ∈ Finset.Icc 1 (N - t), z y (k + t) * star (z y k)) =
        (∑ y ∈ restBox, ∑ k ∈ Finset.Icc 1 N, z y (k + t) * star (z y k)) -
          ∑ y ∈ restBox, ∑ k ∈ Finset.Icc 1 N \ Finset.Icc 1 (N - t),
            z y (k + t) * star (z y k) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [eq_sub_iff_add_eq, add_comm, Finset.sum_sdiff hsub]
    linarith [(Complex.re_le_norm _).trans (hdiff_s ▸ norm_sub_le _ _)]
  have hsq_le : ‖((zdBox d n).card : ℂ)⁻¹ * ∑ x ∈ zdBox d n, @fourier (1 : ℝ) h (Q x)‖ ^ 2 ≤
      U n := by
    have hsum_vdc := Finset.sum_le_sum hvdc
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, Finset.sum_comm] at hsum_vdc
    have hterm : ∀ t ∈ Finset.Icc 1 (H - 1),
        (restBox.card : ℝ)⁻¹ * ∑ y ∈ restBox, ((H - t : ℕ) : ℝ) * C y t ≤
        (H : ℝ) * (H : ℝ) + (H : ℝ) * (N : ℝ) * A t n := fun t ht ↦ by
      rw [← Finset.mul_sum, mul_left_comm]
      have hAnn : 0 ≤ A t n := norm_nonneg _
      have h1 := mul_le_mul_of_nonneg_left (hcorr t ht) (Nat.cast_nonneg (H - t))
      have h2 := mul_le_mul_of_nonneg_right
        (show ((H - t : ℕ) : ℝ) ≤ (H : ℝ) by exact_mod_cast Nat.sub_le H t)
        (add_nonneg (Nat.cast_nonneg t) (mul_nonneg hNpos.le hAnn))
      have htH : (t : ℝ) ≤ (H : ℝ) := by
        exact_mod_cast (Finset.mem_Icc.mp ht).2.trans (Nat.sub_le H 1)
      have h3 := h1.trans h2
      have h4 := mul_le_mul_of_nonneg_left htH hHpos.le
      linarith
    have hsum_H : ∑ _ ∈ Finset.Icc 1 (H - 1), (H : ℝ) * (H : ℝ) ≤ (H : ℝ) ^ 3 := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hc : ((H - 1 + 1 - 1 : ℕ) : ℝ) ≤ (H : ℝ) := by
        exact_mod_cast (by omega : H - 1 + 1 - 1 ≤ H)
      nlinarith [sq_nonneg (H : ℝ)]
    have hinner : (restBox.card : ℝ)⁻¹ * (((restBox.card : ℝ) * ((H : ℝ) * (N : ℝ))) +
        2 * ∑ t ∈ Finset.Icc 1 (H - 1), ∑ y ∈ restBox, ((H - t : ℕ) : ℝ) * C y t) ≤
        (H : ℝ) * (N : ℝ) + 2 * (H : ℝ) ^ 3 +
          2 * (N : ℝ) * (H : ℝ) * ∑ t ∈ Finset.Icc 1 (H - 1), A t n := by
      rw [mul_add, inv_mul_cancel_left₀ hrest_pos.ne', ← mul_assoc,
        mul_comm (restBox.card : ℝ)⁻¹ 2, mul_assoc, Finset.mul_sum]
      have hs := Finset.sum_le_sum hterm; rw [Finset.sum_add_distrib] at hs
      have hpull : (∑ t ∈ Finset.Icc 1 (H - 1), (H : ℝ) * (N : ℝ) * A t n) =
          (N : ℝ) * (H : ℝ) * ∑ t ∈ Finset.Icc 1 (H - 1), A t n := by rw [← Finset.mul_sum]; ring
      linarith
    have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hrhs_nn : 0 ≤ (H : ℝ) * (N : ℝ) + 2 * (H : ℝ) ^ 3 +
        2 * (N : ℝ) * (H : ℝ) * ∑ t ∈ Finset.Icc 1 (H - 1), A t n :=
      add_nonneg (by positivity)
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    refine hcs.trans <| calc
      _ ≤ ((N + H - 1 : ℝ) / ((N : ℝ) ^ 2 * (H : ℝ) ^ 2)) *
            ((restBox.card : ℝ)⁻¹ * (((restBox.card : ℝ) * ((H : ℝ) * (N : ℝ))) +
              2 * ∑ t ∈ Finset.Icc 1 (H - 1), ∑ y ∈ restBox, ((H - t : ℕ) : ℝ) * C y t)) := by
        rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hsum_vdc (inv_nonneg.mpr hrest_pos.le)
      _ ≤ ((N + H : ℝ) / ((N : ℝ) ^ 2 * (H : ℝ) ^ 2)) *
            ((H : ℝ) * (N : ℝ) + 2 * (H : ℝ) ^ 3 +
              2 * (N : ℝ) * (H : ℝ) * ∑ t ∈ Finset.Icc 1 (H - 1), A t n) :=
        (mul_le_mul_of_nonneg_left hinner (div_nonneg (by linarith) (by positivity))).trans <|
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (by positivity))
            hrhs_nn
      _ = U n := by
        have hNcast : (N : ℝ) = 2 * (n : ℝ) + 1 := by simp [N]
        dsimp only [U]; rw [hNcast]
        field_simp [show (2 * (n : ℝ) + 1) ≠ 0 by positivity, hHpos.ne']
  have hnn := norm_nonneg (((zdBox d n).card : ℂ)⁻¹ * ∑ x ∈ zdBox d n, @fourier (1 : ℝ) h (Q x))
  nlinarith

end WeylEngine

/-! ### 5. Algebraic periodicity lemmas and Theorem 2.4 -/

section MultivariateWeylProof

private lemma discreteDeriv_nsmul_dir {G A : Type*} [AddCommGroup G] [AddCommGroup A]
    (m : ℕ) (v : G) (f : G → A) (x : G) :
    discreteDeriv (m • v) f x = ∑ i ∈ Finset.range m, discreteDeriv v f (x - i • v) := by
  induction m with
  | zero => simp [discreteDeriv_apply]
  | succ m ih =>
    rw [succ_nsmul, add_comm, discreteDeriv_add_dir, Finset.sum_range_succ, ih, add_comm]

private lemma discreteDeriv_nsmul_of_stab {G A : Type*} [AddCommGroup G] [AddCommGroup A]
    {v : G} {f : G → A} (hv : v ∈ funcStabilizer (discreteDeriv v f)) (m : ℕ) (x : G) :
    discreteDeriv (m • v) f x = m • discreteDeriv v f x := by
  rw [discreteDeriv_nsmul_dir]
  have hconst : ∀ i ∈ Finset.range m, discreteDeriv v f (x - i • v) = discreteDeriv v f x :=
    fun i _ ↦ by
      have h := ((funcStabilizer (discreteDeriv v f)).nsmul_mem hv i) (x - i • v)
      rw [sub_add_cancel] at h; exact h.symm
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range]

private lemma pow_nsmul_eq_zero_of_isPolyMap_of_nsmul_eq_zero {G A : Type*} [AddCommGroup G]
    [AddCommGroup A] {M r : ℕ} (hM : ∀ g : G, M • g = 0) {φ : G → A}
    (hφ : IsPolyMap r φ) (h0 : φ 0 = 0) : ∀ g : G, (M ^ r) • φ g = 0 := by
  induction r generalizing φ with
  | zero => intro g; simpa [discreteDeriv_apply, h0] using congrFun (hφ g trivial) g
  | succ r ih =>
    have hadd : ∀ x a : G, (M ^ r) • φ (x + a) = (M ^ r) • φ x + (M ^ r) • φ a := fun x a ↦ by
      have h := ih (φ := fun w ↦ discreteDeriv a φ (w + a) - φ a)
        (((hφ a trivial).comp_add_const a).sub (isPolyMapRel_const ⊤ r (φ a)))
        (by simp [discreteDeriv_apply, h0]) x
      simp only [discreteDeriv_apply, add_sub_cancel_right, smul_sub] at h
      rw [sub_eq_zero, sub_eq_iff_eq_add] at h; rw [h, add_comm]
    let f : G →+ A := ⟨⟨fun x ↦ (M ^ r) • φ x, by simp [h0]⟩, hadd⟩
    intro g
    calc (M ^ (r + 1)) • φ g = M • f g := by rw [pow_succ', mul_nsmul']; rfl
      _ = f (M • g) := (map_nsmul f M g).symm
      _ = 0 := by rw [hM g, map_zero]

private def liftQuot {G A : Type*} [AddCommGroup G] (H : AddSubgroup G) (φ : G → A)
    (hper : ∀ x, ∀ u ∈ H, φ (x + u) = φ x) : G ⧸ H → A :=
  Quotient.lift φ fun a b hab ↦ by
    have := hper a (-a + b) (QuotientAddGroup.leftRel_apply.mp hab)
    rw [add_neg_cancel_left] at this; exact this.symm

private lemma isPolyMap_liftQuot {G A : Type*} [AddCommGroup G] [AddCommGroup A]
    (H : AddSubgroup G) : ∀ r (φ : G → A) (hper : ∀ x, ∀ u ∈ H, φ (x + u) = φ x),
      IsPolyMap r φ → IsPolyMap r (liftQuot H φ hper) := by
  intro r; induction r with
  | zero =>
    intro φ hper hφ q _; ext w
    refine Quotient.inductionOn' w fun x ↦ Quotient.inductionOn' q fun v ↦ ?_
    change liftQuot H φ hper (x : G ⧸ H) - liftQuot H φ hper ((x : G ⧸ H) - (v : G ⧸ H)) = 0
    rw [← QuotientAddGroup.mk_sub]; exact congrFun (hφ v trivial) x
  | succ r ih =>
    intro φ hper hφ q _; refine Quotient.inductionOn' q fun v ↦ ?_
    have hper' : ∀ x, ∀ u ∈ H, discreteDeriv v φ (x + u) = discreteDeriv v φ x := fun x u hu ↦ by
      simp [discreteDeriv_apply, add_sub_right_comm, hper _ u hu]
    have heq : discreteDeriv (v : G ⧸ H) (liftQuot H φ hper) =
        liftQuot H (discreteDeriv v φ) hper' := by
      ext w; refine Quotient.inductionOn' w fun x ↦ ?_
      change liftQuot H φ hper (x : G ⧸ H) - liftQuot H φ hper ((x : G ⧸ H) - (v : G ⧸ H)) = _
      rw [← QuotientAddGroup.mk_sub]; rfl
    rw [heq]; exact ih _ hper' (hφ v trivial)

private lemma exists_period_of_nsmul_deriv_eq_zero {G A : Type*} [AddCommGroup G] [AddCommGroup A]
    {T M : ℕ} (hT : 1 ≤ T) (hM : 1 ≤ M) : ∀ r : ℕ, ∃ K : ℕ, 1 ≤ K ∧ ∀ {φ : G → A},
      IsPolyMap r φ → (∀ w : G, T • discreteDeriv (M • w) φ = 0) →
      ∀ w : G, discreteDeriv (K • w) φ = 0 := by
  intro r; induction r with
  | zero => exact ⟨1, le_rfl, fun {φ} hφ _ w ↦ hφ (1 • w) trivial⟩
  | succ r ih =>
    obtain ⟨K', hK', hIH⟩ := ih
    refine ⟨T * (K' * M), Nat.one_le_iff_ne_zero.mpr (by positivity), fun {φ} hφ hTφ w ↦ ?_⟩
    have h1 : ∀ u : G, discreteDeriv (K' • u) (discreteDeriv (M • w) φ) = 0 :=
      hIH (hφ (M • w) trivial) fun u ↦ by
        rw [discreteDeriv_comm, ← discreteDeriv_nsmul, hTφ u, discreteDeriv_zero]
    set v : G := M • w; set v' : G := K' • v
    have hv'_stab : v' ∈ funcStabilizer (discreteDeriv v φ) :=
      discreteDeriv_eq_zero_iff_mem_funcStabilizer.mp (by simpa [v, v'] using h1 (M • w))
    have hv'_self : v' ∈ funcStabilizer (discreteDeriv v' φ) := fun x ↦ by
      rw [discreteDeriv_nsmul_dir, discreteDeriv_nsmul_dir]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [add_sub_right_comm]; exact hv'_stab (x - i • v)
    ext x; simp only [Pi.zero_apply]
    rw [show (T * (K' * M)) • w = T • v' by simp only [v, v', mul_nsmul'],
      discreteDeriv_nsmul_of_stab hv'_self T x, discreteDeriv_nsmul_dir, Finset.smul_sum]
    exact Finset.sum_eq_zero fun i _ ↦ congrFun (hTφ w) (x - i • v)

private lemma exists_nsmul_periodic_of_const_on_subgroup {G A : Type*} [AddCommGroup G]
    [AddCommGroup A] {H : AddSubgroup G} {N : ℕ} (hN : 1 ≤ N) (hNH : ∀ g : G, N • g ∈ H) :
    ∀ r : ℕ, ∃ C : ℕ, 1 ≤ C ∧ ∀ {f : G → A}, IsPolyMap r f → (∀ h ∈ H, f h = f 0) →
      ∀ g : G, ∀ h ∈ H, f (g + C • h) = f g := by
  intro r; induction r with
  | zero => exact ⟨1, le_rfl, fun {f} hf _ g h _ ↦ by
      simpa [discreteDeriv_apply, sub_eq_zero] using congrFun (hf h trivial) (g + h)⟩
  | succ r ih =>
    obtain ⟨C', hC', hIH⟩ := ih
    refine ⟨(C' * N) ^ r * C', Nat.one_le_iff_ne_zero.mpr (by positivity),
      fun {f} hf hconst g h hh ↦ ?_⟩
    have hDh_const : ∀ x ∈ H, discreteDeriv h f x = discreteDeriv h f 0 := fun x hx ↦ by
      simp [discreteDeriv_apply, hconst x hx, hconst (x - h) (H.sub_mem hx hh),
        hconst (-h) (H.neg_mem hh)]
    let H' : AddSubgroup G := H.map (nsmulAddMonoidHom C')
    have hDh_H' : ∀ x : G, ∀ u ∈ H', discreteDeriv h f (x + u) = discreteDeriv h f x := by
      rintro x _ ⟨y, hy, rfl⟩; exact hIH (hf h trivial) hDh_const x y hy
    have hM' : ∀ q : G ⧸ H', (C' * N) • q = 0 := fun q ↦ Quotient.inductionOn' q fun x ↦ by
      change (((C' * N) • x : G) : G ⧸ H') = 0
      rw [QuotientAddGroup.eq_zero_iff]
      exact ⟨N • x, hNH x, by rw [nsmulAddMonoidHom_apply, mul_nsmul']⟩
    have htor : ∀ x : G, ((C' * N) ^ r) • discreteDeriv h f x = 0 := fun x ↦
      pow_nsmul_eq_zero_of_isPolyMap_of_nsmul_eq_zero hM'
        (isPolyMap_liftQuot H' r _ hDh_H' (hf h trivial))
        (by change discreteDeriv h f 0 = 0; simp [discreteDeriv_apply, hconst (-h) (H.neg_mem hh)])
        (x : G ⧸ H')
    set h' : G := C' • h
    have hh'_self : h' ∈ funcStabilizer (discreteDeriv h' f) := fun x ↦ by
      rw [discreteDeriv_nsmul_dir, discreteDeriv_nsmul_dir]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [add_sub_right_comm]; exact hDh_H' (x - i • h) h' ⟨h, hh, rfl⟩
    have hzero := discreteDeriv_nsmul_of_stab hh'_self ((C' * N) ^ r)
      (g + ((C' * N) ^ r * C') • h)
    have htor' : ((C' * N) ^ r) • discreteDeriv h' f (g + ((C' * N) ^ r * C') • h) = 0 := by
      rw [discreteDeriv_nsmul_dir, Finset.smul_sum]; exact Finset.sum_eq_zero fun i _ ↦ htor _
    rw [htor', show ((C' * N) ^ r) • h' = ((C' * N) ^ r * C') • h by simp only [h', mul_nsmul'],
      discreteDeriv_apply, add_sub_cancel_right, sub_eq_zero] at hzero
    exact hzero

private def resMod {d M : ℕ} (hM : (0 : ℤ) < (M : ℤ)) (w : Fin d → ℤ) : Fin d → Fin M :=
  fun j ↦ ⟨(w j % (M : ℤ)).toNat, by
    have := Int.emod_nonneg (w j) hM.ne'; have := Int.emod_lt_of_pos (w j) hM; omega⟩

private lemma resMod_coe {d M : ℕ} (hM : (0 : ℤ) < (M : ℤ)) (w : Fin d → ℤ) (j : Fin d) :
    ((resMod hM w j : ℕ) : ℤ) = w j % (M : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg (w j) hM.ne')

/-- Direct induction on degree `r`: every polynomial map `Q : (Fin d → ℤ) → UnitAddCircle` is
either `(M • ⊤)`-periodic (`M ≥ 1`) or has vanishing normalized Fourier averages on `zdBox d n`. -/
private lemma weyl_dichotomy_zdBox {d : ℕ} : ∀ (r : ℕ) (Q : (Fin d → ℤ) → UnitAddCircle),
    IsPolyMap r Q → (∃ M : ℕ, 1 ≤ M ∧ ∀ x w : Fin d → ℤ, Q (x + M • w) = Q x) ∨
      ∀ h : ℤ, h ≠ 0 → Filter.Tendsto (fun n : ℕ ↦ ((zdBox d n).card : ℂ)⁻¹ *
        ∑ x ∈ zdBox d n, @fourier (1 : ℝ) h (Q x)) Filter.atTop (nhds 0) := by
  intro r; induction r with
  | zero => exact fun Q hQ ↦ Or.inl ⟨1, le_rfl, fun x w ↦ by
      simpa [discreteDeriv_apply, sub_eq_zero] using congrFun (hQ w trivial) (x + w)⟩
  | succ r ih =>
    intro Q hQ
    by_cases hex : ∃ j₀ : Fin d, ¬ ∃ M : ℕ, 1 ≤ M ∧ ∀ x w : Fin d → ℤ,
        discreteDeriv (Pi.single j₀ 1) Q (x + M • w) = discreteDeriv (Pi.single j₀ 1) Q x
    · right; obtain ⟨j₀, hj₀⟩ := hex; intro h hh
      refine tendsto_fourier_zdBox_of_diff Q h j₀ fun t ht ↦ ?_
      let Qt : (Fin d → ℤ) → UnitAddCircle := fun x ↦ Q (x + Pi.single j₀ (t : ℤ)) - Q x
      have hsingle : Pi.single (M := fun _ : Fin d ↦ ℤ) j₀ (t : ℤ) = t • Pi.single j₀ (1 : ℤ) := by
        ext j; by_cases hj : j = j₀ <;> simp [hj]
      have hQt_eq : Qt = fun x ↦ discreteDeriv (t • Pi.single j₀ (1 : ℤ)) Q
          (x + t • Pi.single j₀ (1 : ℤ)) := by ext x; simp [Qt, hsingle, discreteDeriv_apply]
      have hQt_poly : IsPolyMap r Qt :=
        hQt_eq ▸ (hQ (t • Pi.single (M := fun _ : Fin d ↦ ℤ) j₀ (1 : ℤ)) trivial).comp_add_const
          (t • Pi.single (M := fun _ : Fin d ↦ ℤ) j₀ (1 : ℤ))
      refine (ih Qt hQt_poly).resolve_left ?_ h hh
      rintro ⟨M, hM1, hMper⟩; apply hj₀
      have hD_comm : ∀ w : Fin d → ℤ,
          discreteDeriv (t • Pi.single j₀ (1 : ℤ)) (discreteDeriv (M • w) Q) = 0 := fun w ↦ by
        rw [discreteDeriv_comm]; ext x; simp only [Pi.zero_apply, discreteDeriv_apply]
        have h1 := hMper (x - t • Pi.single j₀ (1 : ℤ) - M • w) w
        rw [show x - t • Pi.single j₀ (1 : ℤ) - M • w + M • w =
          x - t • Pi.single j₀ (1 : ℤ) by abel] at h1
        simp only [hQt_eq, sub_add_cancel,
          show x - t • Pi.single j₀ (1 : ℤ) - M • w + t • Pi.single j₀ (1 : ℤ) =
            x - M • w by abel] at h1
        exact sub_eq_zero.mpr h1
      have htor : ∀ w : Fin d → ℤ,
          (t ^ r) • discreteDeriv (M • w) (discreteDeriv (Pi.single j₀ 1) Q) = 0 := fun w ↦ by
        ext x; simp only [Pi.smul_apply, Pi.zero_apply]
        let F : (Fin d → ℤ) → UnitAddCircle := discreteDeriv (M • w) Q
        let ψ : ℤ → UnitAddCircle := fun k ↦ F (x + k • Pi.single j₀ 1) - F x
        have hψ_poly : IsPolyMap r ψ := by
          let φ : ℤ →+ (Fin d → ℤ) :=
            ⟨⟨fun k ↦ k • Pi.single (M := fun _ : Fin d ↦ ℤ) j₀ (1 : ℤ), by simp⟩,
              fun a b ↦ by dsimp; exact add_zsmul (Pi.single (M := fun _ : Fin d ↦ ℤ) j₀ 1) a b⟩
          have h1 := (((hQ (M • w) trivial).comp_add_const x).comp_addMonoidHom_dom (H₀ := ⊤) φ
            fun _ _ ↦ trivial).sub (isPolyMapRel_const ⊤ r (F x))
          rwa [show (fun k : ℤ ↦ F (φ k + x)) - (fun _ ↦ F x) = ψ from
            funext fun k ↦ by simp [ψ, φ, add_comm]] at h1
        let Ht : AddSubgroup ℤ := (nsmulAddMonoidHom t).range
        have hψ_per : ∀ k : ℤ, ∀ u ∈ Ht, ψ (k + u) = ψ k := by
          rintro k _ ⟨m, rfl⟩
          have hzt : t • Pi.single j₀ (1 : ℤ) ∈ funcStabilizer F := fun s ↦ by
            have h1 := congrFun (hD_comm w) (s + t • Pi.single j₀ (1 : ℤ))
            simpa only [F, discreteDeriv_apply, Pi.zero_apply, add_sub_cancel_right,
              sub_eq_zero] using h1
          have hzm := ((funcStabilizer F).zsmul_mem hzt m) (x + k • Pi.single j₀ 1)
          have harg : x + (k + (nsmulAddMonoidHom t) m) • Pi.single j₀ (1 : ℤ) =
              x + k • Pi.single j₀ (1 : ℤ) + m • (t • Pi.single j₀ (1 : ℤ)) := by
            rw [nsmulAddMonoidHom_apply, nsmul_eq_mul, add_zsmul, ← add_assoc]; congr 1
            rw [mul_comm, mul_zsmul, natCast_zsmul]
          simp only [ψ, harg, hzm]
        have hMt : ∀ q : ℤ ⧸ Ht, t • q = 0 := fun q ↦ Quotient.inductionOn' q fun k ↦ by
          change ((t • k : ℤ) : ℤ ⧸ Ht) = 0; rw [QuotientAddGroup.eq_zero_iff]; exact ⟨k, rfl⟩
        have h0 := pow_nsmul_eq_zero_of_isPolyMap_of_nsmul_eq_zero hMt
          (isPolyMap_liftQuot Ht r ψ hψ_per hψ_poly) (by change ψ 0 = 0; simp [ψ])
          ((-1 : ℤ) : ℤ ⧸ Ht)
        change (t ^ r) • (F (x + (-1 : ℤ) • Pi.single j₀ (1 : ℤ)) - F x) = 0 at h0
        rw [discreteDeriv_comm, discreteDeriv_apply, show F x - F (x - Pi.single j₀ 1) =
          -(F (x + (-1 : ℤ) • Pi.single j₀ (1 : ℤ)) - F x) by
          simp only [neg_smul, one_zsmul, ← sub_eq_add_neg]; abel, smul_neg, h0, neg_zero]
      obtain ⟨K, hK1, hK⟩ := exists_period_of_nsmul_deriv_eq_zero (G := Fin d → ℤ)
        (A := UnitAddCircle) (Nat.pow_pos ht) hM1 r
      refine ⟨K, hK1, fun x w ↦ ?_⟩
      simpa [discreteDeriv_apply, sub_eq_zero] using
        congrFun (hK (hQ (Pi.single (M := fun _ : Fin d ↦ ℤ) j₀ (1 : ℤ)) trivial) htor w)
          (x + K • w)
    · push Not at hex; choose Mj hMj1 hMj_per using hex
      set M : ℕ := ∏ j : Fin d, Mj j; have hM1 : 1 ≤ M := Finset.one_le_prod fun j _ ↦ hMj1 j
      have hD_const : ∀ w x, discreteDeriv (M • w) Q x = discreteDeriv (M • w) Q 0 := fun w x ↦ by
        have hej : ∀ j : Fin d, Pi.single j (1 : ℤ) ∈ funcStabilizer (discreteDeriv (M • w) Q) :=
          fun j ↦ discreteDeriv_eq_zero_iff_mem_funcStabilizer.mp <| by
            rw [discreteDeriv_comm]; obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem Mj (Finset.mem_univ j)
            ext z; simp only [Pi.zero_apply, discreteDeriv_apply]
            have h1 := hMj_per j (z - M • w) (c • w)
            rw [show z - M • w + Mj j • (c • w) = z by
              rw [← mul_nsmul', ← hc, sub_add_cancel]] at h1
            exact sub_eq_zero.mpr h1
        have hsum : ∑ j : Fin d, (x j) • Pi.single (M := fun _ : Fin d ↦ ℤ) j (1 : ℤ) = x := by
          ext j; simp [Pi.single_apply]
        have hmem : x ∈ funcStabilizer (discreteDeriv (M • w) Q) := by
          rw [← hsum]; exact (funcStabilizer _).sum_mem fun j _ ↦
            (funcStabilizer _).zsmul_mem (hej j) (x j)
        simpa using hmem 0
      let α (j : Fin d) : UnitAddCircle := discreteDeriv (M • Pi.single j (1 : ℤ)) Q 0
      have hstep1 : ∀ j x, Q (x + M • Pi.single j (1 : ℤ)) = Q x + α j := fun j x ↦ by
        have hd := hD_const (Pi.single j (1 : ℤ)) (x + M • Pi.single j (1 : ℤ))
        simp only [discreteDeriv_apply, add_sub_cancel_right] at hd
        dsimp only [α]; rw [discreteDeriv_apply, ← hd]; abel
      by_cases hall : ∀ j : Fin d, ∃ m : ℕ, 1 ≤ m ∧ m • α j = 0
      · left; choose mj hmj1 hmj0 using hall; set K : ℕ := ∏ j : Fin d, mj j
        have hstepK : ∀ j (k : ℕ) x, Q (x + (k * M) • Pi.single j (1 : ℤ)) = Q x + k • α j := by
          intro j k; induction k with
          | zero => intro x; simp
          | succ k ihk => intro x; rw [Nat.add_mul, one_mul, add_nsmul, ← add_assoc, hstep1, ihk,
              succ_nsmul, add_assoc]
        have hej_stab : ∀ j : Fin d, (K * M) • Pi.single j (1 : ℤ) ∈ funcStabilizer Q :=
          fun j x ↦ by
            obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem mj (Finset.mem_univ j)
            rw [hstepK]; dsimp only [K]; rw [hc, mul_comm, mul_nsmul', hmj0 j, smul_zero, add_zero]
        refine ⟨K * M, Nat.mul_pos (Finset.one_le_prod fun j _ ↦ hmj1 j) hM1, fun x w ↦ ?_⟩
        have hw : (K * M) • w = ∑ j : Fin d, (w j) • ((K * M) • Pi.single j (1 : ℤ)) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]; ring
        exact (hw ▸ (funcStabilizer Q).sum_mem fun j _ ↦
          (funcStabilizer Q).zsmul_mem (hej_stab j) (w j)) x
      · right; push Not at hall; obtain ⟨j₀, hj₀_inf⟩ := hall; intro h hh
        set e : Fin d → ℤ := M • Pi.single j₀ (1 : ℤ); set ζ : ℂ := @fourier (1 : ℝ) h (α j₀)
        have hζpos : 0 < ‖ζ - 1‖ := norm_pos_iff.mpr
          (sub_ne_zero.mpr (fourier_ne_one_of_inf_order hh hj₀_inf))
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
          (tendsto_const_nhds (x := 2 * (M : ℝ) / ‖ζ - 1‖).div_atTop tendsto_two_mul_add_one)
        let f (x : Fin d → ℤ) : ℂ := @fourier (1 : ℝ) h (Q x)
        let S₂ := zdBox d n; let S₁ := S₂.image (· + e)
        have htele : (ζ - 1) * ∑ x ∈ S₂, f x = (∑ y ∈ S₁, f y) - ∑ x ∈ S₂, f x := by
          rw [sub_mul, one_mul, Finset.mul_sum,
            Finset.sum_image fun _ _ _ _ heq ↦ add_right_cancel heq]
          congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
          dsimp only [f, ζ, e]; rw [hstep1 j₀ x, fourier_add_apply, mul_comm]
        have hcard_eq : (S₁ \ S₂).card = (S₂ \ S₁).card := by
          have h1 := Finset.card_sdiff_add_card_inter S₁ S₂
          have h2 := Finset.card_sdiff_add_card_inter S₂ S₁; rw [Finset.inter_comm] at h2
          have hsc : S₁.card = S₂.card := Finset.card_image_of_injective S₂ (add_left_injective e)
          omega
        have hbd_card : (S₂ \ S₁).card ≤ M * (2 * n + 1) ^ (d - 1) := by
          let B : Finset (Fin d → ℤ) := Fintype.piFinset fun j ↦
            if j = j₀ then Finset.Icc (-(n : ℤ)) (-(n : ℤ) + (M : ℤ) - 1)
            else Finset.Icc (-(n : ℤ)) (n : ℤ)
          have hsub : S₂ \ S₁ ⊆ B := fun y hy ↦ by
            rcases Finset.mem_sdiff.mp hy with ⟨hy2, hy1⟩
            refine Fintype.mem_piFinset.mpr fun j ↦ ?_; split_ifs with hj
            · subst hj; refine Finset.mem_Icc.mpr ⟨(mem_zdBox_iff.mp hy2 j).1, ?_⟩
              by_contra hgt; push Not at hgt; apply hy1
              refine Finset.mem_image.mpr
                ⟨y - e, mem_zdBox_iff.mpr fun k ↦ ?_, sub_add_cancel y e⟩
              have hk := mem_zdBox_iff.mp hy2 k; by_cases hkj : k = j
              · subst hkj; simp only [Pi.sub_apply, e, pi_nsmul_apply, Pi.single_eq_same]; omega
              · simp only [Pi.sub_apply, e, pi_nsmul_apply, Pi.single_eq_of_ne hkj, mul_zero,
                  sub_zero]; exact hk
            · exact Finset.mem_Icc.mpr (mem_zdBox_iff.mp hy2 j)
          refine (Finset.card_le_card hsub).trans_eq ?_
          rw [Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
          simp only [↓reduceIte, Int.card_Icc]
          have hprod : (∏ x ∈ Finset.univ.erase j₀,
              (if x = j₀ then Finset.Icc (-(n : ℤ)) (-(n : ℤ) + (M : ℤ) - 1)
               else Finset.Icc (-(n : ℤ)) (n : ℤ)).card) = (2 * n + 1) ^ (d - 1) := by
            rw [Finset.prod_congr rfl fun x hx ↦ show
                (if x = j₀ then Finset.Icc (-(n : ℤ)) (-(n : ℤ) + (M : ℤ) - 1)
                 else Finset.Icc (-(n : ℤ)) (n : ℤ)).card = 2 * n + 1 by
                  simp only [Finset.ne_of_mem_erase hx, ↓reduceIte, Int.card_Icc]; omega,
              Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ,
              Fintype.card_fin]
          rw [hprod]; congr 1; omega
        have hnorm_sum : ‖∑ x ∈ S₂, f x‖ ≤ 2 * (M : ℝ) * ((2 * n + 1 : ℕ) : ℝ) ^ (d - 1) /
            ‖ζ - 1‖ := by
          rw [le_div_iff₀ hζpos, mul_comm _ ‖ζ - 1‖, ← norm_mul, htele]
          have hle := norm_sum_sub_sum_le_card_sdiff S₁ S₂ f fun x ↦ fourier_norm h (Q x)
          have hbc : ((S₂ \ S₁).card : ℝ) ≤ (M : ℝ) * ((2 * n + 1 : ℕ) : ℝ) ^ (d - 1) := by
            exact_mod_cast hbd_card
          rw [hcard_eq] at hle; linarith
        have hd1 : 1 ≤ d := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 j₀
        have hpow : (((2 * n + 1) ^ d : ℕ) : ℝ) =
            ((2 * n + 1 : ℕ) : ℝ) ^ (d - 1) * (2 * (n : ℝ) + 1) := by
          push_cast; rw [← pow_succ, Nat.sub_add_cancel hd1]
        rw [norm_mul, norm_inv, Complex.norm_natCast, card_zdBox]
        refine (mul_le_mul_of_nonneg_left hnorm_sum (by positivity)).trans_eq ?_
        rw [hpow]; field_simp [show (2 * (n : ℝ) + 1) ≠ 0 by positivity,
          show ((2 * n + 1 : ℕ) : ℝ) ^ (d - 1) ≠ 0 by positivity, hζpos.ne']

private lemma tendsto_zdBox_shift_ratio (d : ℕ) (s : ℝ) :
    Filter.Tendsto (fun q : ℕ ↦ (1 + s / (2 * (q : ℝ) + 1)) ^ d) Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun q : ℕ ↦ 1 + s / (2 * (q : ℝ) + 1)) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_two_mul_add_one)
  simpa using h1.pow d

/-- Multidimensional Weyl equidistribution dichotomy: let `P : (Fin d → ℤ) → UnitAddCircle` be
a polynomial map with respect to a finite-index subgroup `Γ ≤ Fin d → ℤ`. Then on every coset
`v + Γ`, `P` is either equidistributed in `UnitAddCircle` or periodic on `v + Γ`. -/
theorem weyl_equidistribution_zd {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} [Γ.FiniteIndex]
    {r : ℕ} {P : (Fin d → ℤ) → UnitAddCircle} (hP : IsPolyMapRel Γ r P) (v : Fin d → ℤ) :
    IsEquidistributedOnCoset Γ v P ∨ IsPeriodicOnCoset Γ v P := by
  classical
  have : Finite ((Fin d → ℤ) ⧸ Γ) := AddSubgroup.finiteIndex_iff_finite_quotient.mp inferInstance
  set M : ℕ := Γ.index; have hMpos : 1 ≤ M := Nat.pos_of_ne_zero Γ.index_ne_zero
  have hMposZ : (0 : ℤ) < (M : ℤ) := by omega
  have hMmem : ∀ w : Fin d → ℤ, M • w ∈ Γ := fun w ↦ (QuotientAddGroup.eq_zero_iff _).mp <| by
    change ((Nat.card ((Fin d → ℤ) ⧸ Γ) • w : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ) = 0
    rw [QuotientAddGroup.mk_nsmul, addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard _)]
  let ua (a : Fin d → Fin M) : Fin d → ℤ := fun j ↦ (a j : ℤ)
  let Rv : Finset (Fin d → Fin M) := Finset.univ.filter fun a ↦ ua a - v ∈ Γ
  have hRv_ne : Rv.Nonempty := ⟨resMod hMposZ v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [show ua (resMod hMposZ v) - v = -(M • (fun j ↦ v j / (M : ℤ))) by
      ext j; simp only [Pi.sub_apply, Pi.neg_apply, pi_nsmul_apply, ua, resMod_coe hMposZ v j]
      linarith [Int.emod_add_mul_ediv (v j) (M : ℤ)]]
    exact Γ.neg_mem (hMmem _)⟩⟩
  let Qa (a : Fin d → Fin M) : (Fin d → ℤ) → UnitAddCircle := fun y ↦ P (ua a + M • y)
  have hQa_poly : ∀ a, IsPolyMap r (Qa a) := fun a ↦ by
    simpa [Qa, add_comm] using
      (hP.comp_add_const (ua a)).comp_addMonoidHom_dom (H₀ := ⊤) (nsmulAddMonoidHom M)
        fun w _ ↦ hMmem w
  by_cases hper : ∃ a ∈ Rv, ∃ K : ℕ, 1 ≤ K ∧ ∀ y z : Fin d → ℤ, Qa a (y + K • z) = Qa a y
  · right; obtain ⟨a₁, ha₁, K, hK1, hKper⟩ := hper
    let fΓ : Γ → UnitAddCircle := fun γ ↦ P (ua a₁ + γ.1)
    have hfΓ_poly : IsPolyMap r fΓ := by
      simpa [fΓ, add_comm] using
        (hP.comp_add_const (ua a₁)).comp_addMonoidHom_dom (H₀ := ⊤) Γ.subtype fun γ _ ↦ γ.2
    let HΓ : AddSubgroup Γ :=
      { carrier := {γ : Γ | ∃ z : Fin d → ℤ, (M * K) • z = γ.1}
        zero_mem' := ⟨0, by simp⟩
        add_mem' := by rintro _ _ ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩; exact ⟨z₁ + z₂, by simp [hz₁, hz₂]⟩
        neg_mem' := by rintro _ ⟨z, hz⟩; exact ⟨-z, by simp [hz]⟩ }
    have hfΓ_const : ∀ h ∈ HΓ, fΓ h = fΓ 0 := by
      rintro h ⟨z, hz⟩; dsimp only [fΓ]; rw [← hz, ZeroMemClass.coe_zero, add_zero, mul_nsmul']
      simpa [Qa] using hKper 0 z
    obtain ⟨C, hC1, hCper⟩ := exists_nsmul_periodic_of_const_on_subgroup (A := UnitAddCircle)
      (H := HΓ) (Nat.mul_pos hMpos hK1)
      (fun γ : Γ ↦ ⟨γ.1, (by simp : ((M * K) • γ).1 = (M * K) • γ.1).symm⟩) r
    let L : AddSubgroup (Fin d → ℤ) := (nsmulAddMonoidHom (C * (M * K))).range
    refine ⟨L, ?_, AddSubgroup.finiteIndex_range_nsmulAddMonoidHom_of_fg _ (by positivity), ?_⟩
    · rintro _ ⟨z, rfl⟩
      rw [nsmulAddMonoidHom_apply,
        show (C * (M * K)) • z = M • ((C * K) • z) by rw [← mul_nsmul']; congr 1; ring]
      exact hMmem _
    · rintro w hw _ ⟨z, rfl⟩
      let γ : Γ := ⟨w - ua a₁, by
        have := Γ.sub_mem hw (Finset.mem_filter.mp ha₁).2; rwa [sub_sub_sub_cancel_right] at this⟩
      let hγ : Γ := ⟨(M * K) • z, by rw [mul_nsmul']; exact hMmem (K • z)⟩
      have hres := hCper hfΓ_poly hfΓ_const γ hγ ⟨z, rfl⟩; dsimp only [fΓ] at hres
      rwa [show ua a₁ + (γ + C • hγ).1 = w + (C * (M * K)) • z by
          simp only [AddSubgroup.coe_add, AddSubgroup.coe_nsmul, γ, hγ, mul_nsmul']; abel,
        show ua a₁ + γ.1 = w by simp [γ]] at hres
  · left; push Not at hper
    refine fun g ↦ tendsto_avg_of_tendsto_fourier (zdBoxCoset Γ v) ?_ P (fun h hh ↦ ?_) g
    · obtain ⟨n₀, hn₀⟩ := exists_subset_zdBox ({v} : Finset (Fin d → ℤ))
      exact Filter.eventually_atTop.mpr ⟨n₀, fun n hn ↦ ⟨v, mem_zdBoxCoset_iff.mpr
        ⟨zdBox_mono hn (hn₀ (Finset.mem_singleton_self v)), by simp⟩⟩⟩
    · let quotBox (a : Fin d → Fin M) (n : ℕ) : Finset (Fin d → ℤ) :=
        (zdBox d (n / M + 1)).filter fun y ↦ ua a + M • y ∈ zdBox d n
      have hsub_quot : ∀ a n, M ≤ n → zdBox d (n / M - 1) ⊆ quotBox a n := fun a n hn y hy ↦ by
        refine Finset.mem_filter.mpr
          ⟨zdBox_mono ((Nat.sub_le (n / M) 1).trans (Nat.le_succ (n / M))) hy,
            mem_zdBox_iff.mpr fun j ↦ ?_⟩
        have hyj := mem_zdBox_iff.mp hy j
        have hq : (M : ℤ) * ((n / M : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.mul_div_le n M
        have hq1 : 1 ≤ n / M := (Nat.le_div_iff_mul_le hMpos).mpr (by omega)
        have ha : (0 : ℤ) ≤ (a j : ℤ) ∧ (a j : ℤ) < (M : ℤ) :=
          ⟨by omega, by exact_mod_cast (a j).isLt⟩
        rw [Nat.cast_sub hq1, Nat.cast_one] at hyj
        simp only [Pi.add_apply, pi_nsmul_apply, ua]; exact ⟨by nlinarith, by nlinarith⟩
      have hpart : ∀ n, (∑ w ∈ zdBoxCoset Γ v n, @fourier (1 : ℝ) h (P w)) =
          ∑ a ∈ Rv, ∑ y ∈ quotBox a n, @fourier (1 : ℝ) h (Qa a y) := fun n ↦ by
        rw [← Finset.sum_sigma Rv (fun a ↦ quotBox a n)
          (fun x ↦ @fourier (1 : ℝ) h (Qa x.1 x.2))]
        refine Finset.sum_bij (fun w _ ↦ (⟨resMod hMposZ w, fun j ↦ w j / (M : ℤ)⟩ :
            Σ _ : Fin d → Fin M, Fin d → ℤ)) ?_ ?_ ?_ ?_
        · intro w hw; rcases mem_zdBoxCoset_iff.mp hw with ⟨hwB, hwv⟩
          have hw_eq : ua (resMod hMposZ w) + M • (fun j ↦ w j / (M : ℤ)) = w := by
            ext j; simp only [Pi.add_apply, pi_nsmul_apply, ua, resMod_coe hMposZ w j]
            exact Int.emod_add_mul_ediv (w j) (M : ℤ)
          refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            Finset.mem_filter.mpr ⟨mem_zdBox_iff.mpr fun j ↦ ?_, hw_eq.symm ▸ hwB⟩⟩
          · have hsub : ua (resMod hMposZ w) - v =
                (w - v) - M • (fun j ↦ w j / (M : ℤ)) := by
              ext j; have hj := congrFun hw_eq j
              simp only [Pi.add_apply, Pi.sub_apply, pi_nsmul_apply] at hj ⊢; linarith
            rw [hsub]; exact Γ.sub_mem hwv (hMmem _)
          · have hwj := mem_zdBox_iff.mp hwB j; have hmod := Int.emod_add_mul_ediv (w j) (M : ℤ)
            have h0 := Int.emod_nonneg (w j) hMposZ.ne'; have hlt := Int.emod_lt_of_pos (w j) hMposZ
            have hq : (n : ℤ) < (M : ℤ) * (((n / M : ℕ) : ℤ) + 1) := by
              have := Nat.div_add_mod n M; have := Nat.mod_lt n hMpos; exact_mod_cast (by nlinarith)
            rw [Nat.cast_add, Nat.cast_one]; exact ⟨by nlinarith, by nlinarith⟩
        · intro w₁ _ w₂ _ heq; rcases Sigma.mk.inj heq with ⟨ha, hy⟩
          have hy' : (fun j ↦ w₁ j / (M : ℤ)) = (fun j ↦ w₂ j / (M : ℤ)) := eq_of_heq hy
          ext j; have h1 := congrArg (fun f : Fin d → Fin M ↦ ((f j : ℕ) : ℤ)) ha
          rw [resMod_coe, resMod_coe] at h1; have h2 := congrFun hy' j
          have h3 := Int.emod_add_mul_ediv (w₁ j) (M : ℤ)
          rw [h1, h2] at h3
          linarith [Int.emod_add_mul_ediv (w₂ j) (M : ℤ)]
        · rintro ⟨a, y⟩ hay; rcases Finset.mem_sigma.mp hay with ⟨ha, hy⟩
          refine ⟨ua a + M • y, mem_zdBoxCoset_iff.mpr ⟨(Finset.mem_filter.mp hy).2, ?_⟩, ?_⟩
          · rw [show ua a + M • y - v = (ua a - v) + M • y by abel]
            exact Γ.add_mem (Finset.mem_filter.mp ha).2 (hMmem y)
          · have ha_eq : resMod hMposZ (ua a + M • y) = a := funext fun j ↦ Fin.ext <| by
              have hlt : (a j : ℤ) < (M : ℤ) := by exact_mod_cast (a j).isLt
              simp only [resMod, Pi.add_apply, pi_nsmul_apply, ua, Int.add_mul_emod_self_left,
                Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt, Int.toNat_natCast]
            have hy_eq : (fun j ↦ (ua a + M • y) j / (M : ℤ)) = y := funext fun j ↦ by
              have hlt : (a j : ℤ) < (M : ℤ) := by exact_mod_cast (a j).isLt
              simp only [Pi.add_apply, pi_nsmul_apply, ua, Int.add_mul_ediv_left _ _ hMposZ.ne',
                Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) hlt, zero_add]
            exact Sigma.ext ha_eq (heq_of_eq hy_eq)
        · intro w _; dsimp only [Qa]; congr 2; ext j
          simp only [Pi.add_apply, pi_nsmul_apply, ua, resMod_coe hMposZ w j]
          exact (Int.emod_add_mul_ediv (w j) (M : ℤ)).symm
      have hdiv_top : Filter.Tendsto (fun n : ℕ ↦ n / M) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_atTop.mpr
          ⟨b * M, fun n hn ↦ (Nat.le_div_iff_mul_le hMpos).mpr hn⟩
      have hrat_hi : Filter.Tendsto (fun q : ℕ ↦ ((zdBox d (q + 1)).card : ℝ) /
          ((zdBox d q).card : ℝ)) Filter.atTop (nhds 1) :=
        (tendsto_zdBox_shift_ratio d 2).congr fun q ↦ by
          rw [card_zdBox, card_zdBox]; push_cast; rw [← div_pow]; congr 1
          have hne : (2 * (q : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hne]; ring
      have hrat_lo : Filter.Tendsto (fun q : ℕ ↦ ((zdBox d (q - 1)).card : ℝ) /
          ((zdBox d q).card : ℝ)) Filter.atTop (nhds 1) := by
        refine (tendsto_zdBox_shift_ratio d (-2)).congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with q hq
        rw [card_zdBox, card_zdBox]; push_cast; rw [Nat.cast_sub hq, ← div_pow]; congr 1
        have hne : (2 * (q : ℝ) + 1) ≠ 0 := by positivity
        push_cast; field_simp [hne]; ring
      have hIa_zero : ∀ a ∈ Rv, Filter.Tendsto (fun n : ℕ ↦
          ‖((zdBox d (n / M)).card : ℂ)⁻¹ * ∑ y ∈ quotBox a n, @fourier (1 : ℝ) h (Qa a y)‖)
          Filter.atTop (nhds 0) := fun a ha ↦ by
        have hnot : ¬ ∃ K : ℕ, 1 ≤ K ∧ ∀ y z : Fin d → ℤ, Qa a (y + K • z) = Qa a y :=
          fun ⟨K, hK1, hK⟩ ↦ let ⟨y, z, hne⟩ := hper a ha K hK1; hne (hK y z)
        have hmain := (tendsto_zero_iff_norm_tendsto_zero.mp <|
            (weyl_dichotomy_zdBox r (Qa a) (hQa_poly a)).resolve_left hnot h hh).comp hdiv_top
        have hbd_lim' : Filter.Tendsto (fun q : ℕ ↦ ((zdBox d (q + 1)).card : ℝ) /
            ((zdBox d q).card : ℝ) - ((zdBox d (q - 1)).card : ℝ) / ((zdBox d q).card : ℝ))
            Filter.atTop (nhds 0) := by simpa only [sub_self] using hrat_hi.sub hrat_lo
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
          (by simpa only [add_zero] using hmain.add (hbd_lim'.comp hdiv_top))
        filter_upwards [Filter.eventually_ge_atTop M] with n hn
        set q := n / M; have hlo := hsub_quot a n hn
        have hhi : quotBox a n ⊆ zdBox d (q + 1) := Finset.filter_subset _ _
        have hqpos : (0 : ℝ) < ((zdBox d q).card : ℝ) := Nat.cast_pos.mpr (card_zdBox_pos d q)
        have hsub1 : zdBox d (q - 1) ⊆ zdBox d q := zdBox_mono (Nat.sub_le q 1)
        have hsub2 : zdBox d q ⊆ zdBox d (q + 1) := zdBox_mono (Nat.le_succ q)
        let f (y : Fin d → ℤ) : ℂ := @fourier (1 : ℝ) h (Qa a y)
        have hdiff_norm : ‖(∑ y ∈ quotBox a n, f y) - ∑ y ∈ zdBox d q, f y‖ ≤
            ((zdBox d (q + 1)).card : ℝ) - ((zdBox d (q - 1)).card : ℝ) := by
          refine (norm_sum_sub_sum_le_card_sdiff (quotBox a n) (zdBox d q) f fun y ↦
              fourier_norm h (Qa a y)).trans ?_
          have hc := Finset.card_le_card
            (s := (quotBox a n \ zdBox d q) ∪ (zdBox d q \ quotBox a n))
            (t := zdBox d (q + 1) \ zdBox d (q - 1)) fun y hy ↦ by
              rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff] at hy; rw [Finset.mem_sdiff]
              rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
              · exact ⟨hhi hy1, fun h ↦ hy2 (hsub1 h)⟩
              · exact ⟨hsub2 hy1, fun h ↦ hy2 (hlo h)⟩
          rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦
              (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1),
            Finset.card_sdiff_of_subset (hsub1.trans hsub2)] at hc
          rw [← Nat.cast_add, ← Nat.cast_sub (Finset.card_le_card (hsub1.trans hsub2))]
          exact_mod_cast hc
        have htri : ‖((zdBox d q).card : ℂ)⁻¹ * ∑ y ∈ quotBox a n, f y‖ ≤
            ‖((zdBox d q).card : ℂ)⁻¹ * ∑ y ∈ zdBox d q, f y‖ +
              ‖((zdBox d q).card : ℂ)⁻¹ * ((∑ y ∈ quotBox a n, f y) - ∑ y ∈ zdBox d q, f y)‖ := by
          rw [show ((zdBox d q).card : ℂ)⁻¹ * ∑ y ∈ quotBox a n, f y =
            ((zdBox d q).card : ℂ)⁻¹ * ∑ y ∈ zdBox d q, f y +
              ((zdBox d q).card : ℂ)⁻¹ * ((∑ y ∈ quotBox a n, f y) - ∑ y ∈ zdBox d q, f y) by ring]
          exact norm_add_le _ _
        refine htri.trans (add_le_add le_rfl ?_)
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        exact (mul_le_mul_of_nonneg_left hdiff_norm (by positivity)).trans_eq
          (by dsimp only [Function.comp_def, q]; ring)
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hsum_zero : Filter.Tendsto (fun n : ℕ ↦
          (((zdBox d (n / M)).card : ℝ) / ((zdBox d (n / M - 1)).card : ℝ)) *
            ∑ a ∈ Rv, ‖((zdBox d (n / M)).card : ℂ)⁻¹ *
              ∑ y ∈ quotBox a n, @fourier (1 : ℝ) h (Qa a y)‖) Filter.atTop (nhds 0) := by
        have hinv : Filter.Tendsto (fun n : ℕ ↦ ((zdBox d (n / M)).card : ℝ) /
            ((zdBox d (n / M - 1)).card : ℝ)) Filter.atTop (nhds 1) := by
          simpa using ((hrat_lo.inv₀ one_ne_zero).comp hdiv_top).congr fun n ↦ by simp [inv_div]
        have hsum_lim : Filter.Tendsto (fun n : ℕ ↦ ∑ a ∈ Rv, ‖((zdBox d (n / M)).card : ℂ)⁻¹ *
            ∑ y ∈ quotBox a n, @fourier (1 : ℝ) h (Qa a y)‖) Filter.atTop (nhds 0) := by
          rw [show (0 : ℝ) = ∑ _ ∈ Rv, (0 : ℝ) by simp]; exact tendsto_finsetSum Rv hIa_zero
        simpa using hinv.mul hsum_lim
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsum_zero
      filter_upwards [Filter.eventually_ge_atTop M] with n hn
      obtain ⟨a₀, ha₀⟩ := hRv_ne
      have hcard_ge : (zdBox d (n / M - 1)).card ≤ (zdBoxCoset Γ v n).card := by
        let gmap : (Fin d → ℤ) → (Fin d → ℤ) := fun y ↦ ua a₀ + M • y
        have hinj : Function.Injective gmap := fun y₁ y₂ heq ↦ funext fun j ↦ by
          have hj := congrFun heq j
          simp only [gmap, Pi.add_apply, nsmul_eq_mul] at hj
          exact mul_left_cancel₀ hMposZ.ne' (add_left_cancel hj)
        rw [← Finset.card_image_of_injective (zdBox d (n / M - 1)) hinj]
        refine Finset.card_le_card fun w hw ↦ ?_
        rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
        refine mem_zdBoxCoset_iff.mpr ⟨(Finset.mem_filter.mp (hsub_quot a₀ n hn hy)).2, ?_⟩
        rw [show gmap y - v = (ua a₀ - v) + M • y by dsimp only [gmap]; abel]
        exact Γ.add_mem (Finset.mem_filter.mp ha₀).2 (hMmem y)
      have hpos1 : (0 : ℝ) < ((zdBox d (n / M - 1)).card : ℝ) :=
        Nat.cast_pos.mpr (card_zdBox_pos d _)
      have hposq : (0 : ℝ) < ((zdBox d (n / M)).card : ℝ) := Nat.cast_pos.mpr (card_zdBox_pos d _)
      rw [hpart n, norm_mul, norm_inv, Complex.norm_natCast]
      calc ((zdBoxCoset Γ v n).card : ℝ)⁻¹ *
            ‖∑ a ∈ Rv, ∑ y ∈ quotBox a n, @fourier (1 : ℝ) h (Qa a y)‖
        _ ≤ ((zdBox d (n / M - 1)).card : ℝ)⁻¹ *
              ∑ a ∈ Rv, ‖∑ y ∈ quotBox a n, @fourier (1 : ℝ) h (Qa a y)‖ :=
          mul_le_mul (inv_anti₀ hpos1 (Nat.cast_le.mpr hcard_ge)) (norm_sum_le _ _)
            (norm_nonneg _) (by positivity)
        _ = (((zdBox d (n / M)).card : ℝ) / ((zdBox d (n / M - 1)).card : ℝ)) *
              ∑ a ∈ Rv, ‖((zdBox d (n / M)).card : ℂ)⁻¹ *
                ∑ y ∈ quotBox a n, @fourier (1 : ℝ) h (Qa a y)‖ := by
          simp_rw [norm_mul, norm_inv, Complex.norm_natCast, ← Finset.mul_sum]
          field_simp [hpos1.ne', hposq.ne']

end MultivariateWeylProof

end Papers.arxiv_2301_11255
