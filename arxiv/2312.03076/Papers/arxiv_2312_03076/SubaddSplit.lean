module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, Anup Rao, "XOR Lemmas for
   Communication via Marginal Information", arXiv:2312.03076v3, https://arxiv.org/abs/2312.03076v3.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03076.Defs
public import Papers.arxiv_2312_03076.Defs
public import Papers.arxiv_2312_03076.MkProtocolDist
public import Papers.arxiv_2312_03076.MarginalInfoBounds
import Papers.arxiv_2312_03076.ProtocolMarginal
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subadditivity Split Distributions

This module formalizes the split construction from Section 4 (`subadd.tex:51-95`) of Iyer and Rao,
*XOR Lemmas for Communication via Marginal Information* (arXiv:2312.03076):

* `SplitM1`, `SplitM2`, `toM1`, `toM2`, `splitQ1`, `splitQ2`, `splitP1`, `splitP2`: the two split
  rectangular and protocol distributions.
* `splitP1_mul_splitP2_eq` (`eqn:p_1.p_2-feature`) and the four subadditivity identities
  `subadd_identities` (`eqn:rectsub`, `eqn:1infosub`, `eqn:2infosub`, `eqn:advsub`).
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

/-! ### Split alphabets `M1`, `M2`, rectangular `q1`, `q2`, and protocol `p1`, `p2` -/

section SubaddSplit

universe u

variable {X₁ X₂ Y₁ Y₂ : Type u} [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]

/-- Message alphabets for $m^{(1)} = (m_0, (y_2, m_1), m_2, \dots, m_r)$ (`defs.tex:67`). -/
@[expose] def SplitM1 {r : ℕ} (Y₂ : Type u) (M : Fin (r + 1) → Type u) : Fin (r + 1) → Type u :=
  fun j => if j.val = 1 then Y₂ × M j else M j

/-- Message alphabets for $m^{(2)} = ((x_1, m_0), m_1, m_2, \dots, m_r)$ (`defs.tex:68`). -/
@[expose] def SplitM2 {r : ℕ} (X₁ : Type u) (M : Fin (r + 1) → Type u) : Fin (r + 1) → Type u :=
  fun j => if j.val = 0 then X₁ × M j else M j

instance instFintypeSplitM1 {r : ℕ} {M : Fin (r + 1) → Type u} [∀ j, Fintype (M j)] :
    ∀ j, Fintype (SplitM1 Y₂ M j) := fun j => by
  unfold SplitM1; split_ifs <;> infer_instance

instance instFintypeSplitM2 {r : ℕ} {M : Fin (r + 1) → Type u} [∀ j, Fintype (M j)] :
    ∀ j, Fintype (SplitM2 X₁ M j) := fun j => by
  unfold SplitM2; split_ifs <;> infer_instance

/-- Assemble $m^{(1)} = (m_0, (y_2, m_1), m_2, \dots, m_r)$ from `(y₂, m)`. -/
def toM1 {r : ℕ} {M : Fin (r + 1) → Type u} (y₂ : Y₂) (m : Transcript M) :
    Transcript (SplitM1 Y₂ M) :=
  fun j => if h : j.val = 1 then cast (by simp [SplitM1, h]) (y₂, m j)
           else cast (by simp [SplitM1, h]) (m j)

/-- Assemble $m^{(2)} = ((x_1, m_0), m_1, m_2, \dots, m_r)$ from `(x₁, m)`. -/
def toM2 {r : ℕ} {M : Fin (r + 1) → Type u} (x₁ : X₁) (m : Transcript M) :
    Transcript (SplitM2 X₁ M) :=
  fun j => if h : j.val = 0 then cast (by simp [SplitM2, h]) (x₁, m j)
           else cast (by simp [SplitM2, h]) (m j)

/-- Recover `(y₂, m)` from `m^(1)` when `r > 0`. -/
def fromM1 {r : ℕ} (hr : 0 < r) {M : Fin (r + 1) → Type u} (m1 : Transcript (SplitM1 Y₂ M)) :
    Y₂ × Transcript M :=
  let i1 : Fin (r + 1) := ⟨1, by omega⟩
  ((cast (by simp [SplitM1, i1]) (m1 i1) : Y₂ × M i1).1,
   fun j => if h : j.val = 1 then (cast (by simp [SplitM1, h]) (m1 j) : Y₂ × M j).2
            else cast (by simp [SplitM1, h]) (m1 j))

/-- Recover `(x₁, m)` from `m^(2)`. -/
def fromM2 {r : ℕ} {M : Fin (r + 1) → Type u} (m2 : Transcript (SplitM2 X₁ M)) :
    X₁ × Transcript M :=
  ((cast (by simp [SplitM2]) (m2 0) : X₁ × M 0).1,
   fun j => if h : j.val = 0 then (cast (by simp [SplitM2, h]) (m2 j) : X₁ × M j).2
            else cast (by simp [SplitM2, h]) (m2 j))

omit [Fintype Y₂] in
theorem fromM1_toM1 {r : ℕ} (hr : 0 < r) {M : Fin (r + 1) → Type u} (y₂ : Y₂) (m : Transcript M) :
    fromM1 hr (toM1 y₂ m) = (y₂, m) := by
  ext
  · simp [fromM1, toM1, cast_cast]
  · simp only [fromM1, toM1]
    rename_i j; by_cases h : j.val = 1 <;> simp [h, cast_cast]

omit [Fintype Y₂] in
theorem toM1_fromM1 {r : ℕ} (hr : 0 < r) {M : Fin (r + 1) → Type u}
    (m1 : Transcript (SplitM1 Y₂ M)) :
    toM1 (fromM1 hr m1).1 (fromM1 hr m1).2 = m1 := by
  funext j
  simp only [toM1, fromM1]
  cases j with
  | mk jv hj =>
    by_cases h : jv = 1
    · subst h
      simp only [↓reduceDIte, cast_cast, Prod.mk.eta]
      exact cast_eq _ _
    · simp [h, cast_cast]

omit [Fintype X₁] in
theorem fromM2_toM2 {r : ℕ} {M : Fin (r + 1) → Type u} (x₁ : X₁) (m : Transcript M) :
    fromM2 (toM2 x₁ m) = (x₁, m) := by
  ext
  · simp [fromM2, toM2, cast_cast]
  · simp only [fromM2, toM2]
    rename_i j; by_cases h : j.val = 0 <;> simp [h, cast_cast]

omit [Fintype X₁] in
theorem toM2_fromM2 {r : ℕ} {M : Fin (r + 1) → Type u} (m2 : Transcript (SplitM2 X₁ M)) :
    toM2 (fromM2 m2).1 (fromM2 m2).2 = m2 := by
  funext j
  simp only [toM2, fromM2]
  cases j with
  | mk jv hj =>
    by_cases h : jv = 0
    · subst h
      simp only [↓reduceDIte]
      exact cast_eq _ _
    · simp [h, cast_cast]

omit [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂] in
/-- First split rectangular distribution $q_1(x_1 y_1 m^{(1)}) = q(y w)$ (`subadd.tex:53`). -/
noncomputable def splitQ1 {r : ℕ} {M : Fin (r + 1) → Type u}
    (q : PMF ((X₁ × X₂) × (Y₁ × Y₂) × Transcript M)) :
    PMF (X₁ × Y₁ × Transcript (SplitM1 Y₂ M)) :=
  q.map fun t => (t.1.1, t.2.1.1, toM1 t.2.1.2 t.2.2)

omit [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂] in
/-- Second split rectangular distribution $q_2(x_2 y_2 m^{(2)}) = q(x w)$ (`subadd.tex:54`). -/
noncomputable def splitQ2 {r : ℕ} {M : Fin (r + 1) → Type u}
    (q : PMF ((X₁ × X₂) × (Y₁ × Y₂) × Transcript M)) :
    PMF (X₂ × Y₂ × Transcript (SplitM2 X₁ M)) :=
  q.map fun t => (t.1.2, t.2.1.2, toM2 t.1.1 t.2.2)

omit [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂] in
theorem splitQ1_apply [Finite X₁] [Finite X₂] [Finite Y₁] [Finite Y₂]
    {r : ℕ} (hr : 0 < r) {M : Fin (r + 1) → Type u} [∀ j, Finite (M j)]
    (q : PMF ((X₁ × X₂) × (Y₁ × Y₂) × Transcript M))
    (x₁ : X₁) (y₁ : Y₁) (y₂ : Y₂) (m : Transcript M) :
    (splitQ1 q (x₁, y₁, toM1 y₂ m)).toReal = (margYW q (y₁, x₁, y₂, m)).toReal := by
  have := Fintype.ofFinite X₁; have := Fintype.ofFinite X₂
  have := Fintype.ofFinite Y₁; have := Fintype.ofFinite Y₂
  have := fun j => Fintype.ofFinite (M j)
  rw [splitQ1, margYW_eq_map, PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
  congr 1; refine Finset.sum_congr rfl fun t _ => ?_
  have hiff : ((x₁, y₁, toM1 y₂ m) = (t.1.1, t.2.1.1, toM1 t.2.1.2 t.2.2)) ↔
      ((y₁, x₁, y₂, m) = (t.2.1.1, t.1.1, t.2.1.2, t.2.2)) := by
    simp only [Prod.mk.injEq]; constructor
    · rintro ⟨h1, h2, h3⟩
      have h4 := congrArg (fromM1 hr) h3
      rw [fromM1_toM1, fromM1_toM1] at h4
      simp only [Prod.mk.injEq] at h4
      exact ⟨h2, h1, h4.1, h4.2⟩
    · rintro ⟨h2, h1, h3, h4⟩; exact ⟨h1, h2, by rw [h3, h4]⟩
  by_cases h : (y₁, x₁, y₂, m) = (t.2.1.1, t.1.1, t.2.1.2, t.2.2)
  · simp only [hiff.mpr h, ↓reduceIte]; simp only [h, ↓reduceIte]
  · simp only [h, mt hiff.mp h, ↓reduceIte]

omit [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂] in
theorem splitQ2_apply [Finite X₁] [Finite X₂] [Finite Y₁] [Finite Y₂]
    {r : ℕ} {M : Fin (r + 1) → Type u} [∀ j, Finite (M j)]
    (q : PMF ((X₁ × X₂) × (Y₁ × Y₂) × Transcript M))
    (x₁ : X₁) (x₂ : X₂) (y₂ : Y₂) (m : Transcript M) :
    (splitQ2 q (x₂, y₂, toM2 x₁ m)).toReal = (margXW q (x₂, x₁, y₂, m)).toReal := by
  have := Fintype.ofFinite X₁; have := Fintype.ofFinite X₂
  have := Fintype.ofFinite Y₁; have := Fintype.ofFinite Y₂
  have := fun j => Fintype.ofFinite (M j)
  rw [splitQ2, margXW_eq_map, PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
  congr 1; refine Finset.sum_congr rfl fun t _ => ?_
  have hiff : ((x₂, y₂, toM2 x₁ m) = (t.1.2, t.2.1.2, toM2 t.1.1 t.2.2)) ↔
      ((x₂, x₁, y₂, m) = (t.1.2, t.1.1, t.2.1.2, t.2.2)) := by
    simp only [Prod.mk.injEq]; constructor
    · rintro ⟨h1, h2, h3⟩
      have h4 := congrArg fromM2 h3
      rw [fromM2_toM2, fromM2_toM2] at h4
      simp only [Prod.mk.injEq] at h4
      exact ⟨h1, h4.1, h2, h4.2⟩
    · rintro ⟨h2, h1, h3, h4⟩; exact ⟨h2, h3, by rw [h1, h4]⟩
  by_cases h : (x₂, x₁, y₂, m) = (t.1.2, t.1.1, t.2.1.2, t.2.2)
  · simp only [hiff.mpr h, ↓reduceIte]; simp only [h, ↓reduceIte]
  · simp only [h, mt hiff.mp h, ↓reduceIte]

omit [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂] in
/-- Rectangularity of `splitQ1` (`subadd.tex:60-66`). -/
theorem isRectangularDist_splitQ1 [Finite X₁] [Finite X₂] [Finite Y₁] [Finite Y₂]
    {r : ℕ} (hr : 0 < r) {M : Fin (r + 1) → Type u} [∀ j, Finite (M j)]
    {μ₁ : PMF (X₁ × Y₁)} {μ₂ : PMF (X₂ × Y₂)}
    {q : PMF ((X₁ × X₂) × (Y₁ × Y₂) × Transcript M)}
    (hq : IsRectangularDist (prodInputDist μ₁ μ₂) q) :
    IsRectangularDist μ₁ (splitQ1 q) := by
  classical
  have := Fintype.ofFinite X₁; have := Fintype.ofFinite X₂
  have := Fintype.ofFinite Y₁; have := Fintype.ofFinite Y₂
  have := fun j => Fintype.ofFinite (M j)
  obtain ⟨A, B, hA, hB, hq_eq⟩ := hq
  refine ⟨fun x₁ m1 => ∑ x₂ : X₂, (μ₂ (x₂, (fromM1 hr m1).1)).toReal * A (x₁, x₂) (fromM1 hr m1).2,
    fun y₁ m1 => B (y₁, (fromM1 hr m1).1) (fromM1 hr m1).2,
    fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (hA _ _),
    fun _ _ => hB _ _,
    fun x₁ y₁ m1 => ?_⟩
  have hm1_eq : m1 = toM1 (fromM1 hr m1).1 (fromM1 hr m1).2 := (toM1_fromM1 hr m1).symm
  set y₂ := (fromM1 hr m1).1
  set m := (fromM1 hr m1).2
  conv_lhs => rw [hm1_eq]
  rw [splitQ1_apply hr]
  -- Expand `margYW` as `∑ x₂, q((x₁, x₂), (y₁, y₂), m)`.
  have hsum : (margYW q (y₁, x₁, y₂, m)).toReal =
      ∑ x₂ : X₂, (q ((x₁, x₂), (y₁, y₂), m)).toReal := by
    rw [margYW_eq_map, PMF.map_apply_toReal, Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x₁]
    · refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single y₁]
      · rw [Finset.sum_eq_single y₂]
        · simp
        · intro y₂' _ hy₂'; exact Finset.sum_eq_zero fun m' _ => by simp [hy₂'.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y₁' _ hy₁'; exact Finset.sum_eq_zero fun y₂' _ =>
          Finset.sum_eq_zero fun m' _ => by simp [hy₁'.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x₁' _ hx₁'; exact Finset.sum_eq_zero fun x₂ _ => Finset.sum_eq_zero fun ym _ => by
        simp [hx₁'.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]
  simp_rw [hq_eq, prodInputDist_apply_toReal]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x₂ _ => by ring

omit [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂] in
/-- Rectangularity of `splitQ2` (`subadd.tex:67`). -/
theorem isRectangularDist_splitQ2 [Finite X₁] [Finite X₂] [Finite Y₁] [Finite Y₂]
    {r : ℕ} {M : Fin (r + 1) → Type u} [∀ j, Finite (M j)]
    {μ₁ : PMF (X₁ × Y₁)} {μ₂ : PMF (X₂ × Y₂)}
    {q : PMF ((X₁ × X₂) × (Y₁ × Y₂) × Transcript M)}
    (hq : IsRectangularDist (prodInputDist μ₁ μ₂) q) :
    IsRectangularDist μ₂ (splitQ2 q) := by
  classical
  have := Fintype.ofFinite X₁; have := Fintype.ofFinite X₂
  have := Fintype.ofFinite Y₁; have := Fintype.ofFinite Y₂
  have := fun j => Fintype.ofFinite (M j)
  obtain ⟨A, B, hA, hB, hq_eq⟩ := hq
  refine ⟨fun x₂ m2 => A ((fromM2 m2).1, x₂) (fromM2 m2).2,
    fun y₂ m2 => ∑ y₁ : Y₁, (μ₁ ((fromM2 m2).1, y₁)).toReal * B (y₁, y₂) (fromM2 m2).2,
    fun _ _ => hA _ _,
    fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (hB _ _),
    fun x₂ y₂ m2 => ?_⟩
  have hm2_eq : m2 = toM2 (fromM2 m2).1 (fromM2 m2).2 := (toM2_fromM2 m2).symm
  set x₁ := (fromM2 m2).1
  set m := (fromM2 m2).2
  conv_lhs => rw [hm2_eq]
  rw [splitQ2_apply]
  have hsum : (margXW q (x₂, x₁, y₂, m)).toReal =
      ∑ y₁ : Y₁, (q ((x₁, x₂), (y₁, y₂), m)).toReal := by
    rw [margXW_eq_map, PMF.map_apply_toReal, Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x₁]
    · rw [Finset.sum_eq_single x₂]
      · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Finset.sum_eq_single y₂]
        · simp
        · intro y₂' _ hy₂'; exact Finset.sum_eq_zero fun m' _ => by simp [hy₂'.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x₂' _ hx₂'; exact Finset.sum_eq_zero fun ym _ => by simp [hx₂'.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x₁' _ hx₁'; exact Finset.sum_eq_zero fun x₂' _ => Finset.sum_eq_zero fun ym _ => by
        simp [hx₁'.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]
  simp_rw [hq_eq, prodInputDist_apply_toReal]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y₁ _ => by ring

/-- Helper: build a conditional PMF on `β` from a joint PMF on `α × β`, using `PMF.uniformOfFintype`
when the marginal probability of `a` is `0`. -/
private noncomputable def condPMFOfJoint {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    (ν : PMF (α × β)) (a : α) : PMF β := by
  classical
  let margA : PMF α := ν.map Prod.fst
  by_cases hpos : 0 < (margA a).toReal
  · refine PMF.ofFintype (fun b => ENNReal.ofReal ((ν (a, b)).toReal / (margA a).toReal)) ?_
    have hr : ∑ b : β, (ν (a, b)).toReal / (margA a).toReal = 1 := by
      rw [← Finset.sum_div, div_eq_one_iff_eq hpos.ne']
      rw [PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ => by
          split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
      · exact Finset.sum_congr rfl fun b _ => by simp
      · intro a' _ ha'; exact Finset.sum_eq_zero fun b _ => by simp [ha'.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
          div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
      hr, ENNReal.ofReal_one]
  · exact PMF.uniformOfFintype β

private theorem condPMFOfJoint_apply {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    (ν : PMF (α × β)) (a : α) (b : β) (hpos : 0 < ((ν.map Prod.fst) a).toReal) :
    (condPMFOfJoint ν a b).toReal = (ν (a, b)).toReal / ((ν.map Prod.fst) a).toReal := by
  unfold condPMFOfJoint
  simp only [hpos, ↓reduceDIte, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

omit [Fintype X₂] in
/-- First split protocol distribution $p_1(x_1 y_1 m^{(1)})$ (`subadd.tex:55`). -/
noncomputable def splitP1 {r : ℕ} (hr : 0 < r) {M : Fin (r + 1) → Type u} [∀ j, Fintype (M j)]
    [∀ j, Nonempty (M j)] [Nonempty Y₂]
    (μ₁ : PMF (X₁ × Y₁))
    (p q : PMF ((X₁ × X₂) × (Y₁ × Y₂) × Transcript M)) :
    PMF (X₁ × Y₁ × Transcript (SplitM1 Y₂ M)) := by
  classical
  -- Round 1 (Alice): `(y₂, m₁) ~ q(y₂, m₁ | x₁, m₀)`.
  -- Round 2k+1 (Alice, k ≥ 1): `m_{2k+1} ~ q(m_{2k+1} | x₁, y₂, m_{<2k+1})`.
  -- Round 2k (Bob): `m_{2k} ~ p(m_{2k} | (y₁, y₂), m_{<2k})`.
  let μ0 : PMF (SplitM1 Y₂ M 0) := (margM0 p).map (cast (by simp [SplitM1]))
  let πA : (i : { i : Fin (r + 1) // 0 < i.val ∧ i.val % 2 = 1 }) →
      X₁ → PrefixLT (SplitM1 Y₂ M) i.1 → PMF (SplitM1 Y₂ M i.1) := fun i x₁ pre =>
    if h1 : i.1.val = 1 then
      let m0 : M 0 := cast (by simp [SplitM1]) (pre ⟨0, by rw [Fin.val_zero]; exact i.2.1⟩)
      let joint1 : PMF ((X₁ × M 0) × (Y₂ × M i.1)) :=
        q.map fun t => ((t.1.1, t.2.2 0), (t.2.1.2, t.2.2 i.1))
      (condPMFOfJoint joint1 (x₁, m0)).map (cast (by simp [SplitM1, h1]))
    else
      -- Extract `y₂` and `m_{<i}` from `pre` (since `i.val ≥ 3 > 1`).
      let i1 : Fin (r + 1) := ⟨1, by omega⟩
      let y₂ : Y₂ := (cast (by simp [SplitM1, i1]) (pre ⟨i1, by dsimp [i1]; omega⟩) : Y₂ × M i1).1
      let preM : PrefixLT M i.1 := fun j =>
        if hj : j.1.val = 1 then (cast (by simp [SplitM1, hj]) (pre j) : Y₂ × M j.1).2
        else cast (by simp [SplitM1, hj]) (pre j)
      let jointI : PMF ((X₁ × Y₂ × PrefixLT M i.1) × M i.1) :=
        q.map fun t => ((t.1.1, t.2.1.2, prefixLT t.2.2 i.1), t.2.2 i.1)
      (condPMFOfJoint jointI (x₁, y₂, preM)).map (cast (by simp [SplitM1, h1]))
  let πB : (i : { i : Fin (r + 1) // 0 < i.val ∧ i.val % 2 = 0 }) →
      Y₁ → PrefixLT (SplitM1 Y₂ M) i.1 → PMF (SplitM1 Y₂ M i.1) := fun i y₁ pre =>
    have hne1 : i.1.val ≠ 1 := by have := i.2.2; omega
    let i1 : Fin (r + 1) := ⟨1, by omega⟩
    let y₂ : Y₂ := (cast (by simp [SplitM1, i1]) (pre ⟨i1, by dsimp [i1]; omega⟩) : Y₂ × M i1).1
    let preM : PrefixLT M i.1 := fun j =>
      if hj : j.1.val = 1 then (cast (by simp [SplitM1, hj]) (pre j) : Y₂ × M j.1).2
      else cast (by simp [SplitM1, hj]) (pre j)
    let jointI : PMF (((Y₁ × Y₂) × PrefixLT M i.1) × M i.1) :=
      p.map fun t => ((t.2.1, prefixLT t.2.2 i.1), t.2.2 i.1)
    (condPMFOfJoint jointI ((y₁, y₂), preM)).map (cast (by simp [SplitM1, hne1]))
  exact mkProtocolDist μ₁ μ0 πA πB

omit [Fintype Y₁] in
/-- Second split protocol distribution $p_2(x_2 y_2 m^{(2)})$ (`subadd.tex:56`). -/
noncomputable def splitP2 {r : ℕ} {M : Fin (r + 1) → Type u} [∀ j, Fintype (M j)]
    [∀ j, Nonempty (M j)]
    (μ₂ : PMF (X₂ × Y₂))
    (p q : PMF ((X₁ × X₂) × (Y₁ × Y₂) × Transcript M)) :
    PMF (X₂ × Y₂ × Transcript (SplitM2 X₁ M)) := by
  classical
  let μ0 : PMF (SplitM2 X₁ M 0) :=
    (q.map fun t => (t.1.1, t.2.2 0)).map (cast (by simp [SplitM2]))
  let πA : (i : { i : Fin (r + 1) // 0 < i.val ∧ i.val % 2 = 1 }) →
      X₂ → PrefixLT (SplitM2 X₁ M) i.1 → PMF (SplitM2 X₁ M i.1) := fun i x₂ pre =>
    have hne0 : i.1.val ≠ 0 := by have := i.2.1; omega
    let x₁ : X₁ := (cast (by simp [SplitM2]) (pre ⟨0, i.2.1⟩) : X₁ × M 0).1
    let preM : PrefixLT M i.1 := fun j =>
      if hj : j.1.val = 0 then (cast (by simp [SplitM2, hj]) (pre j) : X₁ × M j.1).2
      else cast (by simp [SplitM2, hj]) (pre j)
    let jointI : PMF (((X₁ × X₂) × PrefixLT M i.1) × M i.1) :=
      p.map fun t => ((t.1, prefixLT t.2.2 i.1), t.2.2 i.1)
    (condPMFOfJoint jointI ((x₁, x₂), preM)).map (cast (by simp [SplitM2, hne0]))
  let πB : (i : { i : Fin (r + 1) // 0 < i.val ∧ i.val % 2 = 0 }) →
      Y₂ → PrefixLT (SplitM2 X₁ M) i.1 → PMF (SplitM2 X₁ M i.1) := fun i y₂ pre =>
    have hne0 : i.1.val ≠ 0 := by have := i.2.1; omega
    let x₁ : X₁ := (cast (by simp [SplitM2]) (pre ⟨0, i.2.1⟩) : X₁ × M 0).1
    let preM : PrefixLT M i.1 := fun j =>
      if hj : j.1.val = 0 then (cast (by simp [SplitM2, hj]) (pre j) : X₁ × M j.1).2
      else cast (by simp [SplitM2, hj]) (pre j)
    let jointI : PMF ((X₁ × Y₂ × PrefixLT M i.1) × M i.1) :=
      q.map fun t => ((t.1.1, t.2.1.2, prefixLT t.2.2 i.1), t.2.2 i.1)
    (condPMFOfJoint jointI (x₁, y₂, preM)).map (cast (by simp [SplitM2, hne0]))
  exact mkProtocolDist μ₂ μ0 πA πB

omit [Fintype X₂] in
theorem isProtocolDist_splitP1 {r : ℕ} (hr : 0 < r) {M : Fin (r + 1) → Type u} [∀ j, Fintype (M j)]
    [∀ j, Nonempty (M j)] [Nonempty Y₂] (μ₁ : PMF (X₁ × Y₁))
    (p q : PMF ((X₁ × X₂) × (Y₁ × Y₂) × Transcript M)) :
    IsProtocolDist (splitP1 hr μ₁ p q) :=
  isProtocolDist_mkProtocolDist _ _ _ _

omit [Fintype Y₁] in
theorem isProtocolDist_splitP2 {r : ℕ} {M : Fin (r + 1) → Type u} [∀ j, Fintype (M j)]
    [∀ j, Nonempty (M j)] (μ₂ : PMF (X₂ × Y₂))
    (p q : PMF ((X₁ × X₂) × (Y₁ × Y₂) × Transcript M)) :
    IsProtocolDist (splitP2 μ₂ p q) :=
  isProtocolDist_mkProtocolDist _ _ _ _

omit [Fintype X₂] in
theorem margXY_splitP1 {r : ℕ} (hr : 0 < r) {M : Fin (r + 1) → Type u} [∀ j, Fintype (M j)]
    [∀ j, Nonempty (M j)] [Nonempty Y₂] (μ₁ : PMF (X₁ × Y₁))
    (p q : PMF ((X₁ × X₂) × (Y₁ × Y₂) × Transcript M)) :
    margXY (splitP1 hr μ₁ p q) = μ₁ :=
  margXY_mkProtocolDist _ _ _ _

omit [Fintype Y₁] in
theorem margXY_splitP2 {r : ℕ} {M : Fin (r + 1) → Type u} [∀ j, Fintype (M j)]
    [∀ j, Nonempty (M j)] (μ₂ : PMF (X₂ × Y₂))
    (p q : PMF ((X₁ × X₂) × (Y₁ × Y₂) × Transcript M)) :
    margXY (splitP2 μ₂ p q) = μ₂ :=
  margXY_mkProtocolDist _ _ _ _

/-- **Equation (`eqn:p_1.p_2-feature`, `subadd.tex:70-73`)**:
On `q.support ∩ p.support` (with `margXY p = prodInputDist μ₁ μ₂`),
`p₁(x₁, y₁, m^(1)) * p₂(x₂, y₂, m^(2)) = p(x, y, m) * q(w)`. -/
theorem splitP1_mul_splitP2_eq {r : ℕ} (hr : 0 < r) {M : Fin (r + 1) → Type u} [∀ j, Fintype (M j)]
    [∀ j, Nonempty (M j)] [Nonempty Y₂]
    {μ₁ : PMF (X₁ × Y₁)} {μ₂ : PMF (X₂ × Y₂)}
    {p q : PMF ((X₁ × X₂) × (Y₁ × Y₂) × Transcript M)}
    (hp : IsProtocolDist p) (hp_xy : margXY p = prodInputDist μ₁ μ₂)
    (hsupp : q.support ⊆ p.support)
    {x₁ : X₁} {x₂ : X₂} {y₁ : Y₁} {y₂ : Y₂} {m : Transcript M}
    (hmem : ((x₁, x₂), (y₁, y₂), m) ∈ q.support) :
    (splitP1 hr μ₁ p q (x₁, y₁, toM1 y₂ m)).toReal *
      (splitP2 μ₂ p q (x₂, y₂, toM2 x₁ m)).toReal =
      (p ((x₁, x₂), (y₁, y₂), m)).toReal * (margW q (x₁, y₂, m)).toReal := by
  classical
  have hq_pos : 0 < (q ((x₁, x₂), (y₁, y₂), m)).toReal := (pmf_toReal_pos_iff q _).mpr hmem
  have hp_pos : 0 < (p ((x₁, x₂), (y₁, y₂), m)).toReal := (pmf_toReal_pos_iff p _).mpr (hsupp hmem)
  -- Expand both `splitP1` and `splitP2` via `mkProtocolDist_apply`.
  unfold splitP1 splitP2
  rw [mkProtocolDist_apply, mkProtocolDist_apply]
  -- Helper: positivity of `q`-marginals on `q.support`.
  have hq_proj_pos : ∀ {α : Type u} [Fintype α] (g : ((X₁ × X₂) × (Y₁ × Y₂) × Transcript M) → α),
      0 < (q.map g (g ((x₁, x₂), (y₁, y₂), m))).toReal := fun g => by
    have hle : (q ((x₁, x₂), (y₁, y₂), m)).toReal ≤
      (q.map g (g ((x₁, x₂), (y₁, y₂), m))).toReal := by
      rw [PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ => by
          split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
      exact (Finset.single_le_sum (f :=
        fun u => (if g ((x₁, x₂), (y₁, y₂), m) = g u then q u else 0).toReal)
        (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ ((x₁, x₂), (y₁, y₂), m))).trans'
        (by simp)
    linarith
  -- Helper: evaluate `map (fun v => by simpa using v) μ` cleanly.
  have hmap_eq : ∀ {α β : Type u} [Fintype α] [Fintype β] (h : α = β) (ν : PMF α) (a : α),
      (ν.map (cast h) (cast h a)).toReal = (ν a).toReal := by
    intro α β _ _ h; subst h; intro ν a; simp
  -- Evaluate `μ0` of `splitP2`: `q(x₁, m₀)`.
  have hm0_2 : ((((q.map fun t => (t.1.1, t.2.2 0)).map (cast (by simp [SplitM2])))
      (toM2 x₁ m 0))).toReal = ((q.map fun t => (t.1.1, t.2.2 0)) (x₁, m 0)).toReal := by
    have h0 : toM2 x₁ m 0 = cast (by simp [SplitM2]) (x₁, m 0) := by simp [toM2]
    rw [h0]; exact hmap_eq (by simp [SplitM2]) _ _
  -- Evaluate round `i = 1` of `splitP1`: `q(y₂, m₁ | x₁, m₀) = q(x₁, y₂, m₀, m₁) / q(x₁, m₀)`.
  let i1 : { i : Fin (r + 1) // 0 < i.val } := ⟨⟨1, by omega⟩, Nat.zero_lt_one⟩
  have h1_p1 : ∀ (hodd : i1.1.val % 2 = 1),
      (condPMFOfJoint (q.map fun t => ((t.1.1, t.2.2 0), (t.2.1.2, t.2.2 i1.1))) (x₁, m 0) (y₂,
        m i1.1)).toReal =
      ((q.map fun t => ((t.1.1, t.2.2 0), (t.2.1.2, t.2.2 i1.1))) ((x₁, m 0), (y₂,
        m i1.1))).toReal /
      ((q.map fun t => (t.1.1, t.2.2 0)) (x₁, m 0)).toReal := by
    intro _
    have hproj_eq : (q.map fun t => ((t.1.1, t.2.2 0), (t.2.1.2, t.2.2 i1.1))).map Prod.fst =
        q.map fun t => (t.1.1, t.2.2 0) := by simp [PMF.map_comp, Function.comp_def]
    have hpos_m0 : 0 < (((q.map fun t => ((t.1.1, t.2.2 0), (t.2.1.2,
      t.2.2 i1.1))).map Prod.fst) (x₁, m 0)).toReal := by
      rw [hproj_eq]; exact hq_proj_pos (fun t => (t.1.1, t.2.2 0))
    rw [condPMFOfJoint_apply _ _ _ hpos_m0, hproj_eq]
  -- Evaluate round `i` for `q`-factors (`i > 1` odd in `p1`, `i ≥ 2` even in `p2`):
  -- `(q(x₁, y₂, m_{\le i}) / q(x₁, y₂, m_{<i}))`.
  -- And `p`-factors (`i ≥ 2` even in `p1`, `i ≥ 1` odd in `p2`): `condMsgGivenY p` / `condMsgGivenX
  -- p`!
  -- Telescope the `q`-factors to `q(x₁, y₂, m) = margW q (x₁, y₂, m)`!
  -- And combine the `p`-factors via `hp` to `p((x₁, x₂), (y₁, y₂), m)`!
  have hq_tele :
      ((q.map fun t => ((t.1.1, t.2.2 0), (t.2.1.2, t.2.2 i1.1))) ((x₁, m 0), (y₂,
        m i1.1))).toReal *
      (∏ i ∈ Finset.univ.erase i1,
        ((q.map fun t => ((t.1.1, t.2.1.2, prefixLT t.2.2 i.1), t.2.2 i.1))
            ((x₁, y₂, prefixLT m i.1), m i.1)).toReal /
          ((q.map fun t => (t.1.1, t.2.1.2, prefixLT t.2.2 i.1)) (x₁, y₂, prefixLT m i.1)).toReal) =
      (margW q (x₁, y₂, m)).toReal := by
    -- Rewrite the `i = 1` factor as `q(x₁, y₂, m_{\le 1})`, and each `i > 1` factor as `q(x₁, y₂,
    -- m_{\le i}) / q(x₁, y₂, m_{\le i-1})`!
    have hmap_le : ∀ (j : Fin (r + 1)),
        ((q.map fun t => ((t.1.1, t.2.1.2, prefixLT t.2.2 j), t.2.2 j))
          ((x₁, y₂, prefixLT m j), m j)).toReal =
        ((q.map fun t => (t.1.1, t.2.1.2, prefixLE t.2.2 j)) (x₁, y₂, prefixLE m j)).toReal := by
      intro j; rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
      congr 1; refine Finset.sum_congr rfl fun u _ => ?_
      have hiff : (((x₁, y₂, prefixLT m j), m j) = ((u.1.1, u.2.1.2, prefixLT u.2.2 j), u.2.2 j)) ↔
          ((x₁, y₂, prefixLE m j) = (u.1.1, u.2.1.2, prefixLE u.2.2 j)) := by
        simp only [Prod.mk.injEq]; constructor
        · rintro ⟨⟨h1, h2, h3⟩, h4⟩; refine ⟨h1, h2, funext fun k => ?_⟩
          by_cases hk : k.1 = j
          · rcases k with ⟨k1, hk1⟩; dsimp only at hk ⊢; subst hk; exact h4
          · exact congrFun h3 ⟨k.1, by
              have := k.2; have : k.1.val ≠ j.val := fun h => hk (Fin.ext h); omega⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2, funext fun k => congrFun h3 ⟨k.1, le_of_lt k.2⟩⟩,
          congrFun h3 ⟨j, le_rfl⟩⟩
      by_cases h : (x₁, y₂, prefixLE m j) = (u.1.1, u.2.1.2, prefixLE u.2.2 j) <;> simp [h, hiff]
    have hmap_lt_shift : ∀ (j : Fin (r + 1)) (hj : 0 < j.val),
        ((q.map fun t => (t.1.1, t.2.1.2, prefixLT t.2.2 j)) (x₁, y₂, prefixLT m j)).toReal =
        ((q.map fun t => (t.1.1, t.2.1.2, prefixLE t.2.2 ⟨j.val - 1, by omega⟩))
          (x₁, y₂, prefixLE m ⟨j.val - 1, by omega⟩)).toReal := by
      intro j hj; rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
      congr 1; refine Finset.sum_congr rfl fun u _ => ?_
      have hiff : ((x₁, y₂, prefixLT m j) = (u.1.1, u.2.1.2, prefixLT u.2.2 j)) ↔
          ((x₁, y₂, prefixLE m ⟨j.val - 1, by omega⟩) =
            (u.1.1, u.2.1.2, prefixLE u.2.2 ⟨j.val - 1, by omega⟩)) := by
        simp only [Prod.mk.injEq]; constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨h1, h2, funext fun k =>
            congrFun h3 ⟨k.1, by have hk := k.2; dsimp only at hk; omega⟩⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨h1, h2, funext fun k =>
            congrFun h3 ⟨k.1, by have hk := k.2; dsimp only at hk ⊢; omega⟩⟩
      by_cases h : (x₁, y₂, prefixLT m j) = (u.1.1, u.2.1.2, prefixLT u.2.2 j)
      · simp [h, hiff.mp h]
      · simp [h, mt hiff.mpr h]
    have hmap_1 : ((q.map fun t => ((t.1.1, t.2.2 0), (t.2.1.2, t.2.2 i1.1))) ((x₁, m 0), (y₂,
      m i1.1))).toReal =
        ((q.map fun t => (t.1.1, t.2.1.2, prefixLE t.2.2 i1.1)) (x₁, y₂,
          prefixLE m i1.1)).toReal := by
      rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
      congr 1; refine Finset.sum_congr rfl fun u _ => ?_
      have hiff : (((x₁, m 0), (y₂, m i1.1)) = ((u.1.1, u.2.2 0), (u.2.1.2, u.2.2 i1.1))) ↔
          ((x₁, y₂, prefixLE m i1.1) = (u.1.1, u.2.1.2, prefixLE u.2.2 i1.1)) := by
        simp only [Prod.mk.injEq]; constructor
        · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; refine ⟨h1, h3, funext fun k => ?_⟩
          have hk : k.1 = 0 ∨ k.1 = i1.1 := by
            have := k.2; dsimp [i1] at this; rcases (show k.1.val = 0 ∨
              k.1.val = 1 by omega) with h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Fin.ext h)
          rcases k with ⟨k1, hk1⟩; dsimp only at hk ⊢
          rcases hk with hk | hk <;> (subst hk; simp [prefixLE_apply, h2, h4])
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, congrFun h3 ⟨0, by dsimp [i1]; omega⟩⟩, ⟨h2,
          congrFun h3 ⟨i1.1, le_rfl⟩⟩⟩
      by_cases h : (x₁, y₂, prefixLE m i1.1) =
        (u.1.1, u.2.1.2, prefixLE u.2.2 i1.1) <;> simp [h, hiff]
    -- Prove by induction on `n = 1..r` that the product up to `n` equals `q(x₁, y₂, m_{\le n})`!
    have hind : ∀ (n : ℕ) (hn1 : 1 ≤ n) (hnr : n < r + 1),
        ((q.map fun t => (t.1.1, t.2.1.2, prefixLE t.2.2 i1.1)) (x₁, y₂, prefixLE m i1.1)).toReal *
        (∏ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => 1 < j.val ∧ j.val ≤ n),
          ((q.map fun t => (t.1.1, t.2.1.2, prefixLE t.2.2 j)) (x₁, y₂, prefixLE m j)).toReal /
          ((q.map fun t => (t.1.1, t.2.1.2, prefixLE t.2.2 ⟨j.val - 1, by omega⟩))
            (x₁, y₂, prefixLE m ⟨j.val - 1, by omega⟩)).toReal) =
        ((q.map fun t => (t.1.1, t.2.1.2, prefixLE t.2.2 ⟨n, hnr⟩)) (x₁, y₂, prefixLE m ⟨n,
          hnr⟩)).toReal := by
      intro n
      induction n with
      | zero => intro h; omega
      | succ n ih =>
        intro _ hnr
        by_cases hn0 : n = 0
        · subst hn0
          have hempty : (Finset.univ.filter fun j : Fin (r + 1) => 1 < j.val ∧ j.val ≤ 1) = ∅ := by
            ext j; simp
          rw [hempty, Finset.prod_empty, mul_one]
        · let jn : Fin (r + 1) := ⟨n + 1, hnr⟩
          have hfilt : (Finset.univ.filter fun j : Fin (r + 1) => 1 < j.val ∧ j.val ≤ n + 1) =
              insert jn (Finset.univ.filter fun j : Fin (r + 1) => 1 < j.val ∧ j.val ≤ n) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · intro ⟨h1, h2⟩; by_cases h : j = jn; · exact Or.inl h
              · right; have : j.val ≠ n + 1 := fun h' => h (Fin.ext h'); omega
            · rintro (rfl | ⟨h1, h2⟩) <;> [exact ⟨by dsimp [jn]; omega, le_rfl⟩; exact ⟨h1,
              by omega⟩]
          have hnotmem : jn ∉ Finset.univ.filter (fun j : Fin (r + 1) => 1 < j.val ∧
            j.val ≤ n) := by
            simp [jn]
          rw [hfilt, Finset.prod_insert hnotmem]
          have hmul : ∀ a b c : ℝ, a * (b * c) = b * (a * c) := fun a b c => by ring
          rw [hmul, ih (by omega) (by omega)]
          have hpos_n := hq_proj_pos (fun t => (t.1.1, t.2.1.2, prefixLE t.2.2 ⟨n, by omega⟩))
          exact div_mul_cancel₀ _ hpos_n.ne'
    have hprod_eq :
        (∏ i ∈ Finset.univ.erase i1,
          ((q.map fun t => ((t.1.1, t.2.1.2, prefixLT t.2.2 i.1), t.2.2 i.1))
              ((x₁, y₂, prefixLT m i.1), m i.1)).toReal /
            ((q.map fun t => (t.1.1, t.2.1.2, prefixLT t.2.2 i.1)) (x₁, y₂,
              prefixLT m i.1)).toReal) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => 1 < j.val ∧ j.val ≤ r),
          ((q.map fun t => (t.1.1, t.2.1.2, prefixLE t.2.2 j)) (x₁, y₂, prefixLE m j)).toReal /
          ((q.map fun t => (t.1.1, t.2.1.2, prefixLE t.2.2 ⟨j.val - 1, by omega⟩))
            (x₁, y₂, prefixLE m ⟨j.val - 1, by omega⟩)).toReal := by
      refine Finset.prod_bij (fun i _ => i.1)
        (fun i hi => by
          have hne : i ≠ i1 := (Finset.mem_erase.mp hi).1
          have : i.1.val ≠ 1 := fun h => hne (Subtype.ext (Fin.ext h))
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by have := i.2; omega, Nat.le_of_lt_succ i.1.isLt⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun j hj => by
          have h := (Finset.mem_filter.mp hj).2
          have hne : (⟨j, by omega⟩ : { i : Fin (r + 1) // 0 < i.val }) ≠ i1 := by
            intro h'; have hval := congrArg (fun z => z.1.val) h'; dsimp [i1] at hval; omega
          exact ⟨⟨j, by omega⟩, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, rfl⟩)
        (fun i _ => by rw [hmap_le i.1, hmap_lt_shift i.1 i.2])
    rw [hmap_1, hprod_eq, hind r (by omega) (Nat.lt_succ_self r)]
    rw [margW_eq_map, PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
    congr 1; refine Finset.sum_congr rfl fun u _ => ?_
    have hiff : ((x₁, y₂, prefixLE m ⟨r, Nat.lt_succ_self r⟩) =
        (u.1.1, u.2.1.2, prefixLE u.2.2 ⟨r, Nat.lt_succ_self r⟩)) ↔
        ((x₁, y₂, m) = (u.1.1, u.2.1.2, u.2.2)) := by
      simp only [Prod.mk.injEq]; constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, funext fun k => congrFun h3 ⟨k,
        Nat.le_of_lt_succ k.isLt⟩⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, funext fun k => by simp [prefixLE_apply, h3]⟩
    by_cases h : (x₁, y₂, m) = (u.1.1, u.2.1.2, u.2.2) <;> simp [h, hiff]
  -- Evaluate all remaining factors of `splitP1` and `splitP2` and combine!
  -- `p1`: `μ₁ * p(m₀) * q(y₂, m₁ | x₁, m₀) * ∏_{odd i > 1} q(m_i | x₁, y₂, m_{<i}) * ∏_{even i}
  -- p(m_i | y, m_{<i})`.
  -- `p2`: `μ₂ * q(x₁, m₀) * ∏_{odd i ≥ 1} p(m_i | x, m_{<i}) * ∏_{even i} q(m_i | x₁, y₂, m_{<i})`.
  -- Combine `μ₁ * μ₂ = p(xy)`, `q(x₁, m₀) * q(y₂, m₁ | x₁, m₀) = q(x₁, y₂, m₀, m₁)`,
  -- odd `q` + even `q` = `∏_{i > 1} q(...)`, odd `p` + even `p` = `p(x, y, m) / (p(x,y) * p(m₀))`!
  have hp_pos_cond : ∀ (i : { i : Fin (r + 1) // 0 < i.val }),
      (if hodd : i.1.val % 2 = 1 then
        0 < ((p.map fun t => (t.1, prefixLT t.2.2 i.1)) ((x₁, x₂), prefixLT m i.1)).toReal
      else
        0 < ((p.map fun t => (t.2.1, prefixLT t.2.2 i.1)) ((y₁, y₂), prefixLT m i.1)).toReal) :=
          fun i => by
    have hle : ∀ {α : Type u} [Fintype α] (g : ((X₁ × X₂) × (Y₁ × Y₂) × Transcript M) → α),
        (p ((x₁, x₂), (y₁, y₂), m)).toReal ≤ (p.map g (g ((x₁, x₂), (y₁, y₂), m))).toReal :=
          fun g => by
      rw [PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ => by
          split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
      exact (Finset.single_le_sum (f :=
        fun u => (if g ((x₁, x₂), (y₁, y₂), m) = g u then p u else 0).toReal)
        (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ ((x₁, x₂), (y₁, y₂), m))).trans'
        (by simp)
    split_ifs <;> linarith [hle (fun t => (t.1, prefixLT t.2.2 i.1)), hle (fun t => (t.2.1,
      prefixLT t.2.2 i.1))]
  -- Simplify each coordinate of the product in `splitP1` and `splitP2` to standard `q`/`p` ratios.
  have hprod_p1 :
      (∏ i : { i : Fin (r + 1) // 0 < i.val },
        if hodd : i.1.val % 2 = 1 then
          ((if h1 : i.1.val = 1 then
              (condPMFOfJoint (q.map fun t => ((t.1.1, t.2.2 0), (t.2.1.2, t.2.2 i.1)))
                (x₁, cast (by simp [SplitM1])
                  (prefixLT (toM1 y₂ m) i.1 ⟨0, by rw [Fin.val_zero]; exact i.2⟩))).map
                (cast (by simp [SplitM1, h1]))
            else
              (condPMFOfJoint (q.map fun t => ((t.1.1, t.2.1.2, prefixLT t.2.2 i.1), t.2.2 i.1))
                (x₁, (cast (by simp [SplitM1])
                  (prefixLT (toM1 y₂ m) i.1 ⟨⟨1, by omega⟩, by dsimp; omega⟩) :
                  Y₂ × M ⟨1, by omega⟩).1,
                  fun j => if hj : j.1.val = 1 then
                    (cast (by simp [SplitM1, hj]) (prefixLT (toM1 y₂ m) i.1 j) : Y₂ × M j.1).2
                  else cast (by simp [SplitM1, hj]) (prefixLT (toM1 y₂ m) i.1 j))).map
                (cast (by simp [SplitM1, h1]))) (toM1 y₂ m i.1)).toReal
        else
          (((condPMFOfJoint (p.map fun t => ((t.2.1, prefixLT t.2.2 i.1), t.2.2 i.1))
              ((y₁, (cast (by simp [SplitM1])
                (prefixLT (toM1 y₂ m) i.1 ⟨⟨1, by omega⟩, by dsimp; omega⟩) :
                Y₂ × M ⟨1, by omega⟩).1),
                fun j => if hj : j.1.val = 1 then
                  (cast (by simp [SplitM1, hj]) (prefixLT (toM1 y₂ m) i.1 j) : Y₂ × M j.1).2
                else cast (by simp [SplitM1, hj]) (prefixLT (toM1 y₂ m) i.1 j))).map
              (cast (by simp [SplitM1, show i.1.val ≠ 1 from by omega])))
            (toM1 y₂ m i.1)).toReal) =
      (((q.map fun t => ((t.1.1, t.2.2 0), (t.2.1.2, t.2.2 i1.1))) ((x₁, m 0), (y₂,
        m i1.1))).toReal /
        ((q.map fun t => (t.1.1, t.2.2 0)) (x₁, m 0)).toReal) *
      (∏ i ∈ Finset.univ.erase i1,
        if i.1.val % 2 = 1 then
          ((q.map fun t => ((t.1.1, t.2.1.2, prefixLT t.2.2 i.1), t.2.2 i.1)) ((x₁, y₂,
            prefixLT m i.1), m i.1)).toReal /
            ((q.map fun t => (t.1.1, t.2.1.2, prefixLT t.2.2 i.1)) (x₁, y₂, prefixLT m i.1)).toReal
        else condMsgGivenY p i.1 (y₁, y₂) m) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i1)]
    congr 1
    · simp only [i1, Nat.one_mod, ↓reduceDIte]
      have hm0_eq : cast (by simp [SplitM1]) (prefixLT (toM1 y₂ m) i1.1
          ⟨0, by rw [Fin.val_zero]; exact i1.2⟩) = m 0 := by
        simp [prefixLT_apply, toM1, cast_cast]
      have hmi1 : toM1 y₂ m i1.1 = cast (by simp [SplitM1, i1]) (y₂, m i1.1) := by
        simp [toM1, i1]
      rw [hm0_eq, hmi1, hmap_eq (by simp [SplitM1])]
      exact h1_p1 rfl
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hne1 : i.1.val ≠ 1 := fun h => (Finset.mem_erase.mp hi).1 (Subtype.ext (Fin.ext h))
      have hy2_eq : (cast (by simp [SplitM1]) (prefixLT (toM1 y₂ m) i.1
          ⟨⟨1, by omega⟩, by dsimp; omega⟩) : Y₂ × M ⟨1, by omega⟩).1 = y₂ := by
        simp [prefixLT_apply, toM1, cast_cast]
      have hpre_eq : (fun j : { j : Fin (r + 1) // j.val < i.1.val } =>
          if hj : j.1.val = 1 then
            (cast (by simp [SplitM1, hj]) (prefixLT (toM1 y₂ m) i.1 j) : Y₂ × M j.1).2
          else cast (by simp [SplitM1, hj]) (prefixLT (toM1 y₂ m) i.1 j)) = prefixLT m i.1 := by
        funext j; by_cases hj : j.1.val = 1 <;> simp [prefixLT_apply, toM1, hj, cast_cast]
      have hmi : toM1 y₂ m i.1 = cast (by simp [SplitM1, hne1]) (m i.1) := by
        simp [toM1, hne1]
      split_ifs with hodd
      · simp only [hy2_eq, hpre_eq, hmi]
        rw [hmap_eq (by simp [SplitM1, hne1])]
        have hproj_eq : (q.map fun t => ((t.1.1, t.2.1.2, prefixLT t.2.2 i.1),
          t.2.2 i.1)).map Prod.fst =
            q.map fun t => (t.1.1, t.2.1.2, prefixLT t.2.2 i.1) := by
              simp [PMF.map_comp, Function.comp_def]
        have hpos_i : 0 < (((q.map fun t => ((t.1.1, t.2.1.2, prefixLT t.2.2 i.1),
          t.2.2 i.1)).map Prod.fst)
            (x₁, y₂, prefixLT m i.1)).toReal := by
          rw [hproj_eq]; exact hq_proj_pos (fun t => (t.1.1, t.2.1.2, prefixLT t.2.2 i.1))
        rw [condPMFOfJoint_apply _ _ _ hpos_i, hproj_eq]
      · simp only [hy2_eq, hpre_eq, hmi]
        rw [hmap_eq (by simp [SplitM1, hne1])]
        have hproj_eq : (p.map fun t => ((t.2.1, prefixLT t.2.2 i.1), t.2.2 i.1)).map Prod.fst =
            margYPrefixLT p i.1 := by
          simp [margYPrefixLT_eq_map, PMF.map_comp, Function.comp_def]
        have hpos_i : 0 < (((p.map fun t => ((t.2.1, prefixLT t.2.2 i.1), t.2.2 i.1)).map Prod.fst)
            ((y₁, y₂), prefixLT m i.1)).toReal := by
          rw [hproj_eq]; have := hp_pos_cond i; simp only [hodd, ↓reduceDIte] at this; exact this
        rw [condPMFOfJoint_apply _ _ _ hpos_i, hproj_eq]
        simp_rw [condMsgGivenY_eq_div]; congr 1
        rw [margYPrefixLE_eq_map, PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
        congr 1; refine Finset.sum_congr rfl fun u _ => ?_
        have hiff : (((y₁, y₂), prefixLT m i.1), m i.1) = ((u.2.1, prefixLT u.2.2 i.1), u.2.2 i.1) ↔
            ((y₁, y₂), prefixLE m i.1) = (u.2.1, prefixLE u.2.2 i.1) := by
          simp only [Prod.mk.injEq]; constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩; refine ⟨h1, funext fun k => ?_⟩
            by_cases hk : k.1 = i.1
            · rcases k with ⟨k1, hk1⟩; dsimp only at hk ⊢; subst hk; exact h3
            · have hne : k.1.val ≠ i.1.val := fun h => hk (Fin.ext h)
              exact congrFun h2 ⟨k.1, by have := k.2; omega⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨h1, funext fun k => congrFun h2 ⟨k.1, le_of_lt k.2⟩⟩,
            congrFun h2 ⟨i.1, le_rfl⟩⟩
        by_cases h : ((y₁, y₂), prefixLE m i.1) = (u.2.1, prefixLE u.2.2 i.1) <;> simp [h, hiff]
  have hprod_p2 :
      (∏ i : { i : Fin (r + 1) // 0 < i.val },
        if hodd : i.1.val % 2 = 1 then
          (((condPMFOfJoint (p.map fun t => ((t.1, prefixLT t.2.2 i.1), t.2.2 i.1))
              (((cast (by simp [SplitM2]) (prefixLT (toM2 x₁ m) i.1 ⟨0, i.2⟩) : X₁ × M 0).1, x₂),
                fun j => if hj : j.1.val = 0 then
                  (cast (by simp [SplitM2, hj]) (prefixLT (toM2 x₁ m) i.1 j) : X₁ × M j.1).2
                else cast (by simp [SplitM2, hj]) (prefixLT (toM2 x₁ m) i.1 j))).map
              (cast (by simp [SplitM2, show i.1.val ≠ 0 from by omega])))
            (toM2 x₁ m i.1)).toReal
        else
          (((condPMFOfJoint (q.map fun t => ((t.1.1, t.2.1.2, prefixLT t.2.2 i.1), t.2.2 i.1))
              ((cast (by simp [SplitM2]) (prefixLT (toM2 x₁ m) i.1 ⟨0, i.2⟩) : X₁ × M 0).1, y₂,
                fun j => if hj : j.1.val = 0 then
                  (cast (by simp [SplitM2, hj]) (prefixLT (toM2 x₁ m) i.1 j) : X₁ × M j.1).2
                else cast (by simp [SplitM2, hj]) (prefixLT (toM2 x₁ m) i.1 j))).map
              (cast (by simp [SplitM2, show i.1.val ≠ 0 from by omega])))
            (toM2 x₁ m i.1)).toReal) =
      ∏ i : { i : Fin (r + 1) // 0 < i.val },
        if i.1.val % 2 = 1 then condMsgGivenX p i.1 (x₁, x₂) m
        else ((q.map fun t => ((t.1.1, t.2.1.2, prefixLT t.2.2 i.1), t.2.2 i.1)) ((x₁, y₂,
          prefixLT m i.1), m i.1)).toReal /
          ((q.map fun t => (t.1.1, t.2.1.2, prefixLT t.2.2 i.1)) (x₁, y₂,
            prefixLT m i.1)).toReal := by
    refine Finset.prod_congr rfl fun i _ => ?_
    have hne0 : i.1.val ≠ 0 := by have := i.2; omega
    have hx1_eq : (cast (by simp [SplitM2]) (prefixLT (toM2 x₁ m) i.1 ⟨0, i.2⟩) : X₁ × M 0).1 =
        x₁ := by
      simp [prefixLT_apply, toM2, cast_cast]
    have hpre_eq : (fun j : { j : Fin (r + 1) // j.val < i.1.val } =>
        if hj : j.1.val = 0 then
          (cast (by simp [SplitM2, hj]) (prefixLT (toM2 x₁ m) i.1 j) : X₁ × M j.1).2
        else cast (by simp [SplitM2, hj]) (prefixLT (toM2 x₁ m) i.1 j)) = prefixLT m i.1 := by
      funext j; by_cases hj : j.1.val = 0 <;> simp [prefixLT_apply, toM2, hj, cast_cast]
    have hmi : toM2 x₁ m i.1 = cast (by simp [SplitM2, hne0]) (m i.1) := by
      simp [toM2, hne0]
    split_ifs with hodd
    · simp only [hx1_eq, hpre_eq, hmi]
      rw [hmap_eq (by simp [SplitM2, hne0])]
      have hproj_eq : (p.map fun t => ((t.1, prefixLT t.2.2 i.1), t.2.2 i.1)).map Prod.fst =
          margXPrefixLT p i.1 := by
        simp [margXPrefixLT_eq_map, PMF.map_comp, Function.comp_def]
      have hpos_i : 0 < (((p.map fun t => ((t.1, prefixLT t.2.2 i.1), t.2.2 i.1)).map Prod.fst)
          ((x₁, x₂), prefixLT m i.1)).toReal := by
        rw [hproj_eq]; have := hp_pos_cond i; simp only [hodd, ↓reduceDIte] at this; exact this
      rw [condPMFOfJoint_apply _ _ _ hpos_i, hproj_eq]
      simp_rw [condMsgGivenX_eq_div]; congr 1
      rw [margXPrefixLE_eq_map, PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
      congr 1; refine Finset.sum_congr rfl fun u _ => ?_
      have hiff : (((x₁, x₂), prefixLT m i.1), m i.1) = ((u.1, prefixLT u.2.2 i.1), u.2.2 i.1) ↔
          ((x₁, x₂), prefixLE m i.1) = (u.1, prefixLE u.2.2 i.1) := by
        simp only [Prod.mk.injEq]; constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; refine ⟨h1, funext fun k => ?_⟩
          by_cases hk : k.1 = i.1
          · rcases k with ⟨k1, hk1⟩; dsimp only at hk ⊢; subst hk; exact h3
          · have hne : k.1.val ≠ i.1.val := fun h => hk (Fin.ext h)
            exact congrFun h2 ⟨k.1, by have := k.2; omega⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, funext fun k => congrFun h2 ⟨k.1, le_of_lt k.2⟩⟩,
          congrFun h2 ⟨i.1, le_rfl⟩⟩
      by_cases h : ((x₁, x₂), prefixLE m i.1) = (u.1, prefixLE u.2.2 i.1) <;> simp [h, hiff]
    · simp only [hx1_eq, hpre_eq, hmi]
      rw [hmap_eq (by simp [SplitM2, hne0])]
      have hproj_eq : (q.map fun t => ((t.1.1, t.2.1.2, prefixLT t.2.2 i.1),
        t.2.2 i.1)).map Prod.fst =
          q.map fun t => (t.1.1, t.2.1.2, prefixLT t.2.2 i.1) := by
            simp [PMF.map_comp, Function.comp_def]
      have hpos_i : 0 < (((q.map fun t => ((t.1.1, t.2.1.2, prefixLT t.2.2 i.1),
        t.2.2 i.1)).map Prod.fst)
          (x₁, y₂, prefixLT m i.1)).toReal := by
        rw [hproj_eq]; exact hq_proj_pos (fun t => (t.1.1, t.2.1.2, prefixLT t.2.2 i.1))
      rw [condPMFOfJoint_apply _ _ _ hpos_i, hproj_eq]
  rw [hm0_2, hprod_p1, hprod_p2]
  -- Pull out `i1` from `hprod_p2` too, then combine the two products!
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i1)]
  simp only [i1, Nat.one_mod, ↓reduceIte]
  have hcomb_prods :
      (∏ i ∈ Finset.univ.erase i1,
        if i.1.val % 2 = 1 then
          ((q.map fun t => ((t.1.1, t.2.1.2, prefixLT t.2.2 i.1), t.2.2 i.1)) ((x₁, y₂,
            prefixLT m i.1), m i.1)).toReal /
            ((q.map fun t => (t.1.1, t.2.1.2, prefixLT t.2.2 i.1)) (x₁, y₂, prefixLT m i.1)).toReal
        else condMsgGivenY p i.1 (y₁, y₂) m) *
      (∏ i ∈ Finset.univ.erase i1,
        if i.1.val % 2 = 1 then condMsgGivenX p i.1 (x₁, x₂) m
        else ((q.map fun t => ((t.1.1, t.2.1.2, prefixLT t.2.2 i.1), t.2.2 i.1)) ((x₁, y₂,
          prefixLT m i.1), m i.1)).toReal /
          ((q.map fun t => (t.1.1, t.2.1.2, prefixLT t.2.2 i.1)) (x₁, y₂, prefixLT m i.1)).toReal) =
      (∏ i ∈ Finset.univ.erase i1,
        ((q.map fun t => ((t.1.1, t.2.1.2, prefixLT t.2.2 i.1), t.2.2 i.1)) ((x₁, y₂,
          prefixLT m i.1), m i.1)).toReal /
          ((q.map fun t => (t.1.1, t.2.1.2, prefixLT t.2.2 i.1)) (x₁, y₂, prefixLT m i.1)).toReal) *
      (∏ i ∈ Finset.univ.erase i1,
        if i.1.val % 2 =
          1 then condMsgGivenX p i.1 (x₁, x₂) m else condMsgGivenY p i.1 (y₁, y₂) m) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> ring
  have hcancel_m0 : ((q.map fun t => (t.1.1, t.2.2 0)) (x₁, m 0)).toReal ≠ 0 :=
    (hq_proj_pos (fun t => (t.1.1, t.2.2 0))).ne'
  have hp_eq := hp (x₁, x₂) (y₁, y₂) m
  rw [hp_xy, prodInputDist_apply_toReal] at hp_eq
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i1)] at hp_eq
  simp only [i1, Nat.one_mod, ↓reduceIte] at hp_eq
  have hm0_1 : (((margM0 p).map (cast (by simp [SplitM1]))) (toM1 y₂ m 0)).toReal =
      (margM0 p (m 0)).toReal := by
    have h0 : toM1 y₂ m 0 = cast (by simp [SplitM1]) (m 0) := by simp [toM1]
    rw [h0]; exact hmap_eq (by simp [SplitM1]) _ _
  rw [hm0_1, ← hq_tele, hp_eq]
  -- Pure commutative-ring cancellation of `q(x₁, m₀)`!
  calc
    _ = ((μ₁ (x₁, y₁)).toReal * (μ₂ (x₂, y₂)).toReal * (margM0 p (m 0)).toReal *
          condMsgGivenX p i1.1 (x₁, x₂) m *
          ((q.map fun t => ((t.1.1, t.2.2 0), (t.2.1.2, t.2.2 i1.1))) ((x₁, m 0), (y₂,
            m i1.1))).toReal *
          (((q.map fun t => (t.1.1, t.2.2 0)) (x₁, m 0)).toReal /
            ((q.map fun t => (t.1.1, t.2.2 0)) (x₁, m 0)).toReal)) *
        ((∏ i ∈ Finset.univ.erase i1,
            if i.1.val % 2 = 1 then
              ((q.map fun t => ((t.1.1, t.2.1.2, prefixLT t.2.2 i.1), t.2.2 i.1)) ((x₁, y₂,
                prefixLT m i.1), m i.1)).toReal /
                ((q.map fun t => (t.1.1, t.2.1.2, prefixLT t.2.2 i.1)) (x₁, y₂,
                  prefixLT m i.1)).toReal
            else condMsgGivenY p i.1 (y₁, y₂) m) *
          (∏ i ∈ Finset.univ.erase i1,
            if i.1.val % 2 = 1 then condMsgGivenX p i.1 (x₁, x₂) m
            else ((q.map fun t => ((t.1.1, t.2.1.2, prefixLT t.2.2 i.1), t.2.2 i.1)) ((x₁, y₂,
              prefixLT m i.1), m i.1)).toReal /
              ((q.map fun t => (t.1.1, t.2.1.2, prefixLT t.2.2 i.1)) (x₁, y₂,
                prefixLT m i.1)).toReal)) := by ring
    _ = _ := by rw [hcomb_prods, div_self hcancel_m0, mul_one]; ring

/-- **The four subadditivity identities (`eqn:rectsub`, `eqn:1infosub`, `eqn:2infosub`,
`eqn:advsub`, `subadd.tex:79-83`)** on `q.support`. -/
theorem subadd_identities {r : ℕ} (hr : 0 < r) {M : Fin (r + 1) → Type u} [∀ j, Fintype (M j)]
    [∀ j, Nonempty (M j)] [Nonempty Y₂]
    {μ₁ : PMF (X₁ × Y₁)} {μ₂ : PMF (X₂ × Y₂)}
    {p q : PMF ((X₁ × X₂) × (Y₁ × Y₂) × Transcript M)}
    (hp : IsProtocolDist p) (hp_xy : margXY p = prodInputDist μ₁ μ₂)
    (hq : IsRectangularDist (prodInputDist μ₁ μ₂) q) (hsupp : q.support ⊆ p.support)
    (f : X₁ → Y₁ → Bool) (g : X₂ → Y₂ → Bool)
    {x₁ : X₁} {x₂ : X₂} {y₁ : Y₁} {y₂ : Y₂} {m : Transcript M}
    (hmem : ((x₁, x₂), (y₁, y₂), m) ∈ q.support) :
    let q1 := splitQ1 q
    let q2 := splitQ2 q
    let p1 := splitP1 hr μ₁ p q
    let p2 := splitP2 μ₂ p q
    ((q1 (x₁, y₁, toM1 y₂ m)).toReal / (p1 (x₁, y₁, toM1 y₂ m)).toReal) *
      ((q2 (x₂, y₂, toM2 x₁ m)).toReal / (p2 (x₂, y₂, toM2 x₁ m)).toReal) =
      (q ((x₁, x₂), (y₁, y₂), m)).toReal / (p ((x₁, x₂), (y₁, y₂), m)).toReal ∧
    (condXGivenYM q1 x₁ y₁ (toM1 y₂ m) / condXGivenY (margXY p1) x₁ y₁) *
      (condXGivenYM q2 x₂ y₂ (toM2 x₁ m) / condXGivenY (margXY p2) x₂ y₂) =
      condXGivenYM q (x₁, x₂) (y₁, y₂) m / condXGivenY (margXY p) (x₁, x₂) (y₁, y₂) ∧
    (condYGivenXM q1 x₁ y₁ (toM1 y₂ m) / condYGivenX (margXY p1) x₁ y₁) *
      (condYGivenXM q2 x₂ y₂ (toM2 x₁ m) / condYGivenX (margXY p2) x₂ y₂) =
      condYGivenXM q (x₁, x₂) (y₁, y₂) m / condYGivenX (margXY p) (x₁, x₂) (y₁, y₂) ∧
    |∑ y₁' : Y₁, ((margYW q (y₁', x₁, y₂, m)).toReal / (margW q (x₁, y₂, m)).toReal) *
      boolSign (f x₁ y₁')| *
      |∑ x₂' : X₂, ((margXW q (x₂', x₁, y₂, m)).toReal / (margW q (x₁, y₂, m)).toReal) *
        boolSign (g x₂' y₂)| =
      |∑ x' : X₁ × X₂, ∑ y' : Y₁ × Y₂,
        (@ite _ (x'.1 = x₁ ∧
          y'.2 = y₂) (Classical.propDecidable _) ((q (x', y', m)).toReal / (margW q (x₁, y₂,
            m)).toReal) (0)) *
          boolSign (xor (f x'.1 y'.1) (g x'.2 y'.2))| := by
  classical
  dsimp only
  have hmult := cor_multiplicativity hq (x₁ := x₁) (x₂ := x₂) (y₁ := y₁) (y₂ := y₂) (m := m)
  have hq_pos : 0 < (q ((x₁, x₂), (y₁, y₂), m)).toReal := (pmf_toReal_pos_iff q _).mpr hmem
  have hp_pos : 0 < (p ((x₁, x₂), (y₁, y₂), m)).toReal := (pmf_toReal_pos_iff p _).mpr (hsupp hmem)
  have hprod_p := splitP1_mul_splitP2_eq hr hp hp_xy hsupp hmem
  have hq1_eq := splitQ1_apply hr q x₁ y₁ y₂ m
  have hq2_eq := splitQ2_apply q x₁ x₂ y₂ m
  have hw_pos : 0 < (margW q (x₁, y₂, m)).toReal := by
    have hle : (q ((x₁, x₂), (y₁, y₂), m)).toReal ≤ (margW q (x₁, y₂, m)).toReal := by
      rw [margW_apply_toReal]
      have h1 : (q ((x₁, x₂), (y₁, y₂), m)).toReal ≤
          ∑ y₁' : Y₁, (q ((x₁, x₂), (y₁', y₂), m)).toReal :=
        Finset.single_le_sum (f := fun y₁' : Y₁ => (q ((x₁, x₂), (y₁', y₂), m)).toReal)
          (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ y₁)
      exact h1.trans (Finset.single_le_sum
        (f := fun x₂' : X₂ => ∑ y₁' : Y₁, (q ((x₁, x₂'), (y₁', y₂), m)).toReal)
        (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ x₂))
    linarith
  have hp1p2_pos : 0 < (splitP1 hr μ₁ p q (x₁, y₁, toM1 y₂ m)).toReal *
      (splitP2 μ₂ p q (x₂, y₂, toM2 x₁ m)).toReal := by rw [hprod_p]; exact mul_pos hp_pos hw_pos
  have hp1_ne : (splitP1 hr μ₁ p q (x₁, y₁, toM1 y₂ m)).toReal ≠ 0 :=
    fun h => by rw [h, zero_mul] at hp1p2_pos; linarith
  have hp2_ne : (splitP2 μ₂ p q (x₂, y₂, toM2 x₁ m)).toReal ≠ 0 :=
    fun h => by rw [h, mul_zero] at hp1p2_pos; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) `eqn:rectsub`
    rw [hq1_eq, hq2_eq, div_mul_div_comm, hprod_p, mul_comm (margYW q _).toReal, hmult.2.1]
    field_simp
  · -- (2) `eqn:1infosub`
    rw [margXY_splitP1, margXY_splitP2, hp_xy]
    have hq1_c : condXGivenYM (splitQ1 q) x₁ y₁ (toM1 y₂ m) =
        (margYW q (y₁, x₁, y₂, m)).toReal / (margYM q ((y₁, y₂), m)).toReal := by
      simp_rw [condXGivenYM_eq_div]; rw [hq1_eq]; congr 1
      have hmy : margYM (splitQ1 q) (y₁, toM1 y₂ m) = margYM q ((y₁, y₂), m) := by
        rw [margYM_eq_map, margYM_eq_map, splitQ1, PMF.map_comp, PMF.map_apply, PMF.map_apply,
          tsum_fintype,
          tsum_fintype]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hiff : ((y₁, toM1 y₂ m) = (u.2.1.1, toM1 u.2.1.2 u.2.2)) ↔
            (((y₁, y₂), m) = (u.2.1, u.2.2)) := by
          simp only [Prod.mk.injEq]; constructor
          · rintro ⟨h1, h2⟩; have h3 := congrArg (fromM1 hr) h2
            rw [fromM1_toM1, fromM1_toM1] at h3
            simp only [Prod.mk.injEq] at h3; exact ⟨Prod.ext h1 h3.1, h3.2⟩
          · rintro ⟨h1, h2⟩
            have hy1 : y₁ = u.2.1.1 := congrArg Prod.fst h1
            have hy2 : y₂ = u.2.1.2 := congrArg Prod.snd h1
            exact ⟨hy1, by rw [hy2, h2]⟩
        dsimp only [Function.comp_def]
        by_cases h : ((y₁, y₂), m) = (u.2.1, u.2.2)
        · simp only [hiff.mpr h, ↓reduceIte]; simp only [h, ↓reduceIte]
        · simp only [h, mt hiff.mp h, ↓reduceIte]
      rw [hmy]
    have hq2_c : condXGivenYM (splitQ2 q) x₂ y₂ (toM2 x₁ m) =
        (margXW q (x₂, x₁, y₂, m)).toReal / (margW q (x₁, y₂, m)).toReal := by
      simp_rw [condXGivenYM_eq_div]; rw [hq2_eq]; congr 1
      have hmy : margYM (splitQ2 q) (y₂, toM2 x₁ m) = margW q (x₁, y₂, m) := by
        rw [margYM_eq_map, margW_eq_map, splitQ2, PMF.map_comp, PMF.map_apply, PMF.map_apply,
          tsum_fintype,
          tsum_fintype]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hiff : ((y₂, toM2 x₁ m) = (u.2.1.2, toM2 u.1.1 u.2.2)) ↔
            ((x₁, y₂, m) = (u.1.1, u.2.1.2, u.2.2)) := by
          simp only [Prod.mk.injEq]; constructor
          · rintro ⟨h1, h2⟩; have h3 := congrArg fromM2 h2; rw [fromM2_toM2, fromM2_toM2] at h3
            simp only [Prod.mk.injEq] at h3; exact ⟨h3.1, h1, h3.2⟩
          · rintro ⟨h1, h2, h3⟩; exact ⟨h2, by rw [h1, h3]⟩
        dsimp only [Function.comp_def]
        by_cases h : (x₁, y₂, m) = (u.1.1, u.2.1.2, u.2.2)
        · simp only [hiff.mpr h, ↓reduceIte]; simp only [h, ↓reduceIte]
        · simp only [h, mt hiff.mp h, ↓reduceIte]
      rw [hmy]
    have hp_c : condXGivenY (prodInputDist μ₁ μ₂) (x₁, x₂) (y₁, y₂) =
        condXGivenY μ₁ x₁ y₁ * condXGivenY μ₂ x₂ y₂ := by
      simp_rw [condXGivenY_eq_div]
      rw [prodInputDist_apply_toReal, div_mul_div_comm]
      congr 1
      have hprod : ((prodInputDist μ₁ μ₂).map Prod.snd (y₁, y₂)).toReal =
          ∑ a : X₁ × X₂, (prodInputDist μ₁ μ₂ (a, (y₁, y₂))).toReal := by
        rw [PMF.map_apply_toReal, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single (y₁, y₂)]
        · simp
        · intro b _ hb; simp [hb.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hm1 : (μ₁.map Prod.snd y₁).toReal = ∑ a : X₁, (μ₁ (a, y₁)).toReal := by
        rw [PMF.map_apply_toReal, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single y₁]
        · simp
        · intro b _ hb; simp [hb.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hm2 : (μ₂.map Prod.snd y₂).toReal = ∑ a : X₂, (μ₂ (a, y₂)).toReal := by
        rw [PMF.map_apply_toReal, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single y₂]
        · simp
        · intro b _ hb; simp [hb.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hprod, hm1, hm2, Fintype.sum_prod_type, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun x₁' _ => Finset.sum_congr rfl fun x₂' _ =>
        prodInputDist_apply_toReal μ₁ μ₂ x₁' x₂' y₁ y₂
    rw [hq1_c, hq2_c, hp_c, div_mul_div_comm]
    congr 1
    simp_rw [condXGivenYM_eq_div]
    rw [div_mul_div_comm, mul_comm (margYW q _).toReal, hmult.2.1,
      mul_div_mul_right _ _ hw_pos.ne']
  · -- (3) `eqn:2infosub`
    rw [margXY_splitP1, margXY_splitP2, hp_xy]
    have hq1_c : condYGivenXM (splitQ1 q) x₁ y₁ (toM1 y₂ m) =
        (margYW q (y₁, x₁, y₂, m)).toReal / (margW q (x₁, y₂, m)).toReal := by
      simp_rw [condYGivenXM_eq_div]; rw [hq1_eq]; congr 1
      have hmx : margXM (splitQ1 q) (x₁, toM1 y₂ m) = margW q (x₁, y₂, m) := by
        rw [margXM_eq_map, margW_eq_map, splitQ1, PMF.map_comp, PMF.map_apply, PMF.map_apply,
          tsum_fintype,
          tsum_fintype]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hiff : ((x₁, toM1 y₂ m) = (u.1.1, toM1 u.2.1.2 u.2.2)) ↔
            ((x₁, y₂, m) = (u.1.1, u.2.1.2, u.2.2)) := by
          simp only [Prod.mk.injEq]; constructor
          · rintro ⟨h1, h2⟩; have h3 := congrArg (fromM1 hr) h2
            rw [fromM1_toM1, fromM1_toM1] at h3
            simp only [Prod.mk.injEq] at h3; exact ⟨h1, h3.1, h3.2⟩
          · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by rw [h2, h3]⟩
        dsimp only [Function.comp_def]
        by_cases h : (x₁, y₂, m) = (u.1.1, u.2.1.2, u.2.2)
        · simp only [hiff.mpr h, ↓reduceIte]; simp only [h, ↓reduceIte]
        · simp only [h, mt hiff.mp h, ↓reduceIte]
      rw [hmx]
    have hq2_c : condYGivenXM (splitQ2 q) x₂ y₂ (toM2 x₁ m) =
        (margXW q (x₂, x₁, y₂, m)).toReal / (margXM q ((x₁, x₂), m)).toReal := by
      simp_rw [condYGivenXM_eq_div]; rw [hq2_eq]; congr 1
      have hmx : margXM (splitQ2 q) (x₂, toM2 x₁ m) = margXM q ((x₁, x₂), m) := by
        rw [margXM_eq_map, margXM_eq_map, splitQ2, PMF.map_comp, PMF.map_apply, PMF.map_apply,
          tsum_fintype,
          tsum_fintype]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hiff : ((x₂, toM2 x₁ m) = (u.1.2, toM2 u.1.1 u.2.2)) ↔
            (((x₁, x₂), m) = (u.1, u.2.2)) := by
          simp only [Prod.mk.injEq]; constructor
          · rintro ⟨h1, h2⟩; have h3 := congrArg fromM2 h2; rw [fromM2_toM2, fromM2_toM2] at h3
            simp only [Prod.mk.injEq] at h3; exact ⟨Prod.ext h3.1 h1, h3.2⟩
          · rintro ⟨h1, h2⟩
            have hx1 : x₁ = u.1.1 := congrArg Prod.fst h1
            have hx2 : x₂ = u.1.2 := congrArg Prod.snd h1
            exact ⟨hx2, by rw [hx1, h2]⟩
        dsimp only [Function.comp_def]
        by_cases h : ((x₁, x₂), m) = (u.1, u.2.2)
        · simp only [hiff.mpr h, ↓reduceIte]; simp only [h, ↓reduceIte]
        · simp only [h, mt hiff.mp h, ↓reduceIte]
      rw [hmx]
    have hp_c : condYGivenX (prodInputDist μ₁ μ₂) (x₁, x₂) (y₁, y₂) =
        condYGivenX μ₁ x₁ y₁ * condYGivenX μ₂ x₂ y₂ := by
      simp_rw [condYGivenX_eq_div]
      rw [prodInputDist_apply_toReal, div_mul_div_comm]
      congr 1
      have hprod : ((prodInputDist μ₁ μ₂).map Prod.fst (x₁, x₂)).toReal =
          ∑ b : Y₁ × Y₂, (prodInputDist μ₁ μ₂ ((x₁, x₂), b)).toReal := by
        rw [PMF.map_apply_toReal, Fintype.sum_prod_type, Finset.sum_eq_single (x₁, x₂)]
        · exact Finset.sum_congr rfl fun b _ => by simp
        · intro a' _ ha'; exact Finset.sum_eq_zero fun b _ => by simp [ha'.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hm1 : (μ₁.map Prod.fst x₁).toReal = ∑ b : Y₁, (μ₁ (x₁, b)).toReal := by
        rw [PMF.map_apply_toReal, Fintype.sum_prod_type, Finset.sum_eq_single x₁]
        · exact Finset.sum_congr rfl fun b _ => by simp
        · intro a' _ ha'; exact Finset.sum_eq_zero fun b _ => by simp [ha'.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hm2 : (μ₂.map Prod.fst x₂).toReal = ∑ b : Y₂, (μ₂ (x₂, b)).toReal := by
        rw [PMF.map_apply_toReal, Fintype.sum_prod_type, Finset.sum_eq_single x₂]
        · exact Finset.sum_congr rfl fun b _ => by simp
        · intro a' _ ha'; exact Finset.sum_eq_zero fun b _ => by simp [ha'.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hprod, hm1, hm2, Fintype.sum_prod_type, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun y₁' _ => Finset.sum_congr rfl fun y₂' _ =>
        prodInputDist_apply_toReal μ₁ μ₂ x₁ x₂ y₁' y₂'
    rw [hq1_c, hq2_c, hp_c, div_mul_div_comm]
    congr 1
    simp_rw [condYGivenXM_eq_div]
    rw [div_mul_div_comm, mul_comm (margYW q _).toReal, hmult.2.1,
      mul_comm (margW q _).toReal, mul_div_mul_right _ _ hw_pos.ne']
  · -- (4) `eqn:advsub`
    rw [← abs_mul]
    congr 1
    rw [Finset.sum_mul_sum]
    simp_rw [Fintype.sum_prod_type]
    -- Match `(x', y')` with `x'.1 = x₁ ∧ y'.2 = y₂`!
    rw [Finset.sum_eq_single x₁]
    · conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y₁' _ => ?_
      refine Finset.sum_congr rfl fun x₂' _ => ?_
      rw [Finset.sum_eq_single y₂]
      · simp only [and_self, ↓reduceIte, boolSign_xor]
        have h1 := (cor_multiplicativity hq (x₁ := x₁) (x₂ := x₂') (y₁ := y₁') (y₂ := y₂) (m :=
          m)).1
        -- `q((x₁, x₂'), (y₁', y₂), m) / q(w) = (q(y₁', w) / q(w)) * (q(x₂', w) / q(w))`!
        rw [h1]; ring
      · intro y₂' _ hy₂'; simp [hy₂']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x₁' _ hx₁'
      exact Finset.sum_eq_zero fun x₂' _ => Finset.sum_eq_zero fun y₁' _ =>
        Finset.sum_eq_zero fun y₂' _ => by simp [hx₁']
    · intro h; exact absurd (Finset.mem_univ _) h

end SubaddSplit

theorem SplitM1_apply.{u} {r : ℕ} (Y₂ : Type u) (M : Fin (r + 1) → Type u) (j : Fin (r + 1)) :
    SplitM1 Y₂ M j = if j.val = 1 then Y₂ × M j else M j := rfl

theorem SplitM2_apply.{u} {r : ℕ} (X₁ : Type u) (M : Fin (r + 1) → Type u) (j : Fin (r + 1)) :
    SplitM2 X₁ M j = if j.val = 0 then X₁ × M j else M j := rfl

end Papers.arxiv_2312_03076
