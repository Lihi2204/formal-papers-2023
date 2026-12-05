module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Dolan, "A fixed point theorem for
   COFEs", arXiv:2306.01662, https://arxiv.org/abs/2306.01662. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Papers.arxiv_2306_01662.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# OFEs as 1-Bounded Bisected Ultrametric Spaces and Cauchy Completeness

Formalizes the metric-space viewpoint of OFEs and COFEs from Section 2 (`main.tex:284-329`) and
the ultrametric characterization of contractivity on fixed points from Section 5
(`main.tex:411-424`) of Stephen Dolan, *A fixed point theorem for COFEs* (`arXiv:2306.01662`).

## Main definitions

* `Papers.arxiv_2306_01662.ofeDist`: the OFE distance
  `d(a, b) = inf { 2⁻ⁿ | n ∈ ℕ, a ≡ₙ b }`.
* `Papers.arxiv_2306_01662.AsMetric`: wrapper equipping an OFE `A` with its canonical
  1-bounded bisected ultrametric `MetricSpace` and `IsUltrametricDist` instances.
* `Papers.arxiv_2306_01662.OFE.ofBisectedUltrametric`: converse construction turning any
  1-bounded bisected ultrametric space into an OFE recovering the original metric.

## Main results

* `Papers.arxiv_2306_01662.ofeDist_le_one`, `Papers.arxiv_2306_01662.ofeDist_bisected`,
  `Papers.arxiv_2306_01662.ofeDist_triangle_max`: `ofeDist` is a 1-bounded bisected
  ultrametric.
* `Papers.arxiv_2306_01662.OFE.IsCoherent.isCauchy`,
  `Papers.arxiv_2306_01662.OFE.IsCauchy.exists_coherent_subseq`,
  `Papers.arxiv_2306_01662.OFE.cauchyComplete_iff_coherentComplete`: equivalence of coherent
  completeness and Cauchy completeness, with agreement of limits.
* `Papers.arxiv_2306_01662.completeSpace_asMetric_iff_coherentComplete`: equivalence with
  Mathlib's `CompleteSpace (AsMetric A)`.
* `Papers.arxiv_2306_01662.isContractive_iff_contractingWith`: an OFE map is contractive if
  and only if it is `ContractingWith (1 / 2)` on `AsMetric A`.
* `Papers.arxiv_2306_01662.isContractiveOnFixedPoints_iff_ofeDist`: ultrametric distance
  characterization of contractivity on fixed points.
-/

public section

namespace Papers.arxiv_2306_01662

universe u

open Filter NNReal Topology

section Distance

variable {A : Type u} [OFE A]

/-- The set `{ 2⁻ⁿ | n ∈ ℕ, a ≡ₙ b }` whose infimum defines the OFE distance. -/
private def ofeDistSet (a b : A) : Set ℝ :=
  { r : ℝ | ∃ n : ℕ, OFE.equiv n a b ∧ r = (2 : ℝ)⁻¹ ^ n }

private theorem one_mem_ofeDistSet (a b : A) : (1 : ℝ) ∈ ofeDistSet a b :=
  ⟨0, OFE.equiv_zero a b, by norm_num⟩

private theorem ofeDistSet_nonempty (a b : A) : (ofeDistSet a b).Nonempty :=
  ⟨1, one_mem_ofeDistSet a b⟩

private theorem ofeDistSet_bddBelow (a b : A) : BddBelow (ofeDistSet a b) := by
  refine ⟨0, ?_⟩
  rintro r ⟨n, -, rfl⟩
  positivity

/-- The distance function `d(a, b) = inf { 2⁻ⁿ | n ∈ ℕ, a ≡ₙ b }` induced by an OFE
(`main.tex:286-290`). -/
noncomputable def ofeDist (a b : A) : ℝ :=
  sInf (ofeDistSet a b)

/-- The OFE distance is nonnegative. -/
theorem ofeDist_nonneg (a b : A) : 0 ≤ ofeDist a b := by
  apply Real.sInf_nonneg
  rintro r ⟨n, -, rfl⟩
  positivity

/-- The OFE distance is 1-bounded: `d(a, b) ≤ 1` (`main.tex:293`). -/
theorem ofeDist_le_one (a b : A) : ofeDist a b ≤ 1 :=
  csInf_le (ofeDistSet_bddBelow a b) (one_mem_ofeDistSet a b)

/-- If `a ≡ₙ b`, then `d(a, b) ≤ 2⁻ⁿ`. -/
theorem ofeDist_le_two_inv_pow {n : ℕ} {a b : A} (h : OFE.equiv n a b) :
    ofeDist a b ≤ (2 : ℝ)⁻¹ ^ n :=
  csInf_le (ofeDistSet_bddBelow a b) ⟨n, h, rfl⟩

/-- If `¬ (a ≡ₘ₊₁ b)`, then `2⁻ᵐ ≤ d(a, b)`. -/
theorem two_inv_pow_le_ofeDist_of_not_equiv_succ {m : ℕ} {a b : A}
    (h : ¬ OFE.equiv (m + 1) a b) : (2 : ℝ)⁻¹ ^ m ≤ ofeDist a b := by
  apply le_csInf (ofeDistSet_nonempty a b)
  rintro r ⟨k, hk, rfl⟩
  have hkm : k ≤ m := by
    by_contra hlt
    exact h (OFE.equiv_antitone (Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt)) hk)
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hkm

/-- Characterization of approximate equality via the OFE distance:
`d(a, b) ≤ 2⁻ⁿ ↔ a ≡ₙ b`. -/
theorem ofeDist_le_two_inv_pow_iff {n : ℕ} {a b : A} :
    ofeDist a b ≤ (2 : ℝ)⁻¹ ^ n ↔ OFE.equiv n a b := by
  constructor
  · intro hd
    by_contra hne
    cases n with
    | zero => exact hne (OFE.equiv_zero a b)
    | succ m =>
      have hge : (2 : ℝ)⁻¹ ^ m ≤ ofeDist a b := two_inv_pow_le_ofeDist_of_not_equiv_succ hne
      have hlt : (2 : ℝ)⁻¹ ^ (m + 1) < (2 : ℝ)⁻¹ ^ m := by
        rw [pow_succ]
        have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m := by positivity
        linarith
      linarith
  · exact ofeDist_le_two_inv_pow

/-- Distance from a point to itself is `0`. -/
@[simp]
theorem ofeDist_self (a : A) : ofeDist a a = 0 := by
  apply le_antisymm _ (ofeDist_nonneg a a)
  by_contra hpos
  push Not at hpos
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (show (2 : ℝ)⁻¹ < 1 by norm_num)
  have hle : ofeDist a a ≤ (2 : ℝ)⁻¹ ^ n := ofeDist_le_two_inv_pow (OFE.equiv_refl n a)
  linarith

/-- Symmetry of the OFE distance. -/
theorem ofeDist_comm (a b : A) : ofeDist a b = ofeDist b a := by
  unfold ofeDist ofeDistSet
  congr 1
  ext r
  constructor <;> rintro ⟨n, h, rfl⟩ <;> exact ⟨n, OFE.equiv_symm h, rfl⟩

/-- The OFE distance is bisected: it takes only the values `0` and `2⁻ⁿ` (`n : ℕ`)
(`main.tex:294`). -/
theorem ofeDist_bisected (a b : A) : ofeDist a b = 0 ∨ ∃ n : ℕ, ofeDist a b = (2 : ℝ)⁻¹ ^ n := by
  classical
  by_cases hab : a = b
  · left
    simpa only [hab] using ofeDist_self b
  · right
    have hex : ∃ k : ℕ, ¬ OFE.equiv k a b := by
      by_contra hall
      push Not at hall
      exact hab (OFE.equiv_ext hall)
    let k₀ := Nat.find hex
    have hk₀ : ¬ OFE.equiv k₀ a b := Nat.find_spec hex
    have hk₀_ne : k₀ ≠ 0 := fun h0 ↦ hk₀ (h0 ▸ OFE.equiv_zero a b)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk₀_ne
    have hprev : OFE.equiv m a b := by
      by_contra hnot
      have hlt : m < Nat.find hex := by
        change m < k₀
        rw [hm]
        exact Nat.lt_succ_self m
      exact Nat.find_min hex hlt hnot
    refine ⟨m, le_antisymm (ofeDist_le_two_inv_pow hprev) ?_⟩
    have hk₀' : ¬ OFE.equiv (m + 1) a b := by simpa only [hm] using hk₀
    exact two_inv_pow_le_ofeDist_of_not_equiv_succ hk₀'

/-- Separation axiom: `d(a, b) = 0 ↔ a = b`. -/
@[simp]
theorem ofeDist_eq_zero_iff (a b : A) : ofeDist a b = 0 ↔ a = b := by
  constructor
  · intro h
    apply OFE.equiv_ext
    intro n
    rw [← ofeDist_le_two_inv_pow_iff, h]
    positivity
  · rintro rfl
    exact ofeDist_self a

/-- Strong (ultrametric) triangle inequality for `ofeDist`:
`d(a, c) ≤ max (d(a, b)) (d(b, c))` (`main.tex:295`). -/
theorem ofeDist_triangle_max (a b c : A) : ofeDist a c ≤ max (ofeDist a b) (ofeDist b c) := by
  rcases ofeDist_bisected a b with hab0 | ⟨m, hm⟩
  · have hEq : a = b := (ofeDist_eq_zero_iff a b).mp hab0
    subst hEq
    exact le_max_right _ _
  · rcases ofeDist_bisected b c with hbc0 | ⟨n, hn⟩
    · have hEq : b = c := (ofeDist_eq_zero_iff b c).mp hbc0
      subst hEq
      exact le_max_left _ _
    · let k := min m n
      have hmax : max ((2 : ℝ)⁻¹ ^ m) ((2 : ℝ)⁻¹ ^ n) = (2 : ℝ)⁻¹ ^ k := by
        dsimp only [k]
        rcases le_total m n with hmn | hnm
        · rw [min_eq_left hmn, max_eq_left]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn
        · rw [min_eq_right hnm, max_eq_right]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hnm
      rw [hm, hn, hmax, ofeDist_le_two_inv_pow_iff]
      have habk : OFE.equiv k a b :=
        ofeDist_le_two_inv_pow_iff.mp (hm.symm ▸ pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (min_le_left m n))
      have hbck : OFE.equiv k b c :=
        ofeDist_le_two_inv_pow_iff.mp (hn.symm ▸ pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (min_le_right m n))
      exact OFE.equiv_trans habk hbck

/-- Ordinary triangle inequality for `ofeDist`. -/
theorem ofeDist_triangle (a b c : A) : ofeDist a c ≤ ofeDist a b + ofeDist b c := by
  calc
    ofeDist a c ≤ max (ofeDist a b) (ofeDist b c) := ofeDist_triangle_max a b c
    _ ≤ ofeDist a b + ofeDist b c := max_le (le_add_of_nonneg_right (ofeDist_nonneg b c))
      (le_add_of_nonneg_left (ofeDist_nonneg a b))

end Distance

/-- Wrapper viewing an OFE `A` as a 1-bounded bisected ultrametric space (`main.tex:284-296`). -/
@[ext]
structure AsMetric (A : Type u) where
  /-- The underlying element of the OFE. -/
  val : A

namespace AsMetric

/-- Lift a self-map `f : A → A` to `AsMetric A → AsMetric A`. -/
@[expose, simps]
def map {A : Type u} (f : A → A) (x : AsMetric A) : AsMetric A :=
  ⟨f x.val⟩

/-- Iterating `AsMetric.map f` corresponds to iterating `f` on the underlying value. -/
@[simp]
theorem map_iterate_val {A : Type u} (f : A → A) (n : ℕ) (x : AsMetric A) :
    ((map f)^[n] x).val = f^[n] x.val := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih => simpa only [Function.iterate_succ_apply, map_val] using ih (map f x)

noncomputable instance instMetricSpace {A : Type u} [OFE A] : MetricSpace (AsMetric A) where
  dist x y := ofeDist x.val y.val
  dist_self x := ofeDist_self x.val
  dist_comm x y := ofeDist_comm x.val y.val
  dist_triangle x y z := ofeDist_triangle x.val y.val z.val
  eq_of_dist_eq_zero h := AsMetric.ext ((ofeDist_eq_zero_iff _ _).mp h)

/-- Distance in `AsMetric A` is `ofeDist` on underlying elements. -/
@[simp]
theorem dist_eq {A : Type u} [OFE A] (x y : AsMetric A) :
    dist x y = ofeDist x.val y.val :=
  rfl

/-- `AsMetric A` satisfies Mathlib's `IsUltrametricDist` (`main.tex:295`). -/
instance instIsUltrametricDist {A : Type u} [OFE A] : IsUltrametricDist (AsMetric A) where
  dist_triangle_max x y z := ofeDist_triangle_max x.val y.val z.val

instance instNonempty {A : Type u} [Nonempty A] : Nonempty (AsMetric A) :=
  ‹Nonempty A›.map AsMetric.mk

end AsMetric

section Converse

/-- Any 1-bounded bisected ultrametric space induces an OFE (`a ≡ₙ b ↔ dist a b ≤ 2⁻ⁿ`)
(`main.tex:284-296`). -/
@[instance_reducible]
def OFE.ofBisectedUltrametric (A : Type u) [MetricSpace A] [IsUltrametricDist A]
    (hbound : ∀ a b : A, dist a b ≤ 1) : OFE A where
  equiv n a b := dist a b ≤ (2 : ℝ)⁻¹ ^ n
  equiv_refl n a := by
    rw [dist_self]
    positivity
  equiv_symm h := by rwa [dist_comm]
  equiv_trans hab hbc := (IsUltrametricDist.dist_triangle_max _ _ _).trans (max_le hab hbc)
  equiv_zero a b := by simpa only [pow_zero] using hbound a b
  equiv_antitone hmn h :=
    h.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn)
  equiv_ext h := by
    apply eq_of_dist_eq_zero
    apply le_antisymm _ dist_nonneg
    by_contra hpos
    push Not at hpos
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (show (2 : ℝ)⁻¹ < 1 by norm_num)
    linarith [h n]

/-- When a 1-bounded ultrametric is also bisected, the OFE distance induced by
`OFE.ofBisectedUltrametric` coincides with the original metric `dist` (`main.tex:286-296`). -/
theorem ofeDist_ofBisectedUltrametric (A : Type u) [MetricSpace A] [IsUltrametricDist A]
    (hbound : ∀ a b : A, dist a b ≤ 1)
    (hbisect : ∀ a b : A, dist a b = 0 ∨ ∃ n : ℕ, dist a b = (2 : ℝ)⁻¹ ^ n)
    (a b : A) :
    @ofeDist A (OFE.ofBisectedUltrametric A hbound) a b = dist a b := by
  let _ : OFE A := OFE.ofBisectedUltrametric A hbound
  rcases hbisect a b with h0 | ⟨n, hn⟩
  · have hab : a = b := eq_of_dist_eq_zero h0
    rw [h0, hab, ofeDist_self]
  · apply le_antisymm
    · rw [hn]
      exact @ofeDist_le_two_inv_pow A (OFE.ofBisectedUltrametric A hbound) n a b hn.le
    · rw [hn]
      apply @two_inv_pow_le_ofeDist_of_not_equiv_succ A (OFE.ofBisectedUltrametric A hbound) n a b
      change ¬ (dist a b ≤ (2 : ℝ)⁻¹ ^ (n + 1))
      rw [hn, pow_succ]
      have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
      linarith

end Converse

section CauchyEquivalence

variable {A : Type u} [OFE A]

/-- Every coherent sequence in an OFE is OFE Cauchy (`main.tex:311`). -/
theorem OFE.IsCoherent.isCauchy {x : ℕ → A} (hx : OFE.IsCoherent x) : OFE.IsCauchy x := by
  rw [OFE.isCauchy_iff]
  intro n
  refine ⟨n, fun i hi j hj ↦ ?_⟩
  exact OFE.equiv_trans (OFE.equiv_symm (hx.equiv_of_le hi)) (hx.equiv_of_le hj)

/-- Every OFE Cauchy sequence contains a strictly increasing coherent subsequence
(`main.tex:311-312`). -/
theorem OFE.IsCauchy.exists_coherent_subseq {x : ℕ → A} (hx : OFE.IsCauchy x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ OFE.IsCoherent (x ∘ φ) := by
  classical
  rw [OFE.isCauchy_iff] at hx
  choose k hk using hx
  let φ : ℕ → ℕ := Nat.rec (k 0) (fun n prev ↦ max (prev + 1) (k (n + 1)))
  have hφ_ge : ∀ n : ℕ, k n ≤ φ n := by
    intro n
    cases n with
    | zero => exact le_rfl
    | succ m => exact le_max_right _ _
  have hφ_strict : StrictMono φ :=
    strictMono_nat_of_lt_succ fun n ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ n)) (le_max_left _ _)
  refine ⟨φ, hφ_strict, OFE.isCoherent_iff.mpr fun n ↦ ?_⟩
  have hle1 : k n ≤ φ n := hφ_ge n
  have hle2 : k n ≤ φ (n + 1) := hle1.trans (hφ_strict (Nat.lt_succ_self n)).le
  exact hk n (φ n) hle1 (φ (n + 1)) hle2

/-- An OFE limit of a sequence is also an OFE-convergence limit (`main.tex:312`). -/
theorem OFE.IsLimit.convergesTo {x : ℕ → A} {a : A} (ha : OFE.IsLimit x a) :
    OFE.ConvergesTo x a := by
  rw [OFE.convergesTo_iff]
  intro n
  exact ⟨n, fun i hi ↦ OFE.equiv_antitone hi (OFE.isLimit_iff.mp ha i)⟩

/-- For a coherent sequence, OFE convergence agrees with OFE limits (`main.tex:312`). -/
theorem OFE.IsCoherent.isLimit_of_convergesTo {x : ℕ → A} {a : A}
    (hx : OFE.IsCoherent x) (ha : OFE.ConvergesTo x a) : OFE.IsLimit x a := by
  rw [OFE.isLimit_iff]
  intro n
  obtain ⟨k, hk⟩ := OFE.convergesTo_iff.mp ha n
  let i := max n k
  exact OFE.equiv_trans (hx.equiv_of_le (le_max_left n k)) (hk i (le_max_right n k))

/-- If a subsequence of an OFE Cauchy sequence has an OFE limit `a`, then the full sequence
OFE-converges to `a` (`main.tex:312`). -/
theorem OFE.IsCauchy.convergesTo_of_subseq_isLimit {x : ℕ → A} {φ : ℕ → ℕ} {a : A}
    (hx : OFE.IsCauchy x) (hφ : StrictMono φ) (ha : OFE.IsLimit (x ∘ φ) a) :
    OFE.ConvergesTo x a := by
  rw [OFE.convergesTo_iff]
  intro n
  obtain ⟨k, hk⟩ := OFE.isCauchy_iff.mp hx n
  refine ⟨k, fun i hi ↦ ?_⟩
  let m := max n k
  have hm_ge_k : k ≤ φ m := (le_max_right n k).trans (hφ.id_le m)
  have hm_ge_n : n ≤ m := le_max_left n k
  exact OFE.equiv_trans (hk i hi (φ m) hm_ge_k)
    (OFE.equiv_antitone hm_ge_n (OFE.isLimit_iff.mp ha m))

/-- Equivalence between Cauchy completeness and coherent completeness for OFEs
(`main.tex:309-312`). -/
theorem OFE.cauchyComplete_iff_coherentComplete :
    (∀ x : ℕ → A, OFE.IsCauchy x → ∃ a : A, OFE.ConvergesTo x a) ↔
      (∀ x : ℕ → A, OFE.IsCoherent x → ∃ a : A, OFE.IsLimit x a) := by
  constructor
  · intro hc x hx
    obtain ⟨a, ha⟩ := hc x hx.isCauchy
    exact ⟨a, hx.isLimit_of_convergesTo ha⟩
  · intro hcoh x hx
    obtain ⟨φ, hφ, hsub⟩ := hx.exists_coherent_subseq
    obtain ⟨a, ha⟩ := hcoh (x ∘ φ) hsub
    exact ⟨a, hx.convergesTo_of_subseq_isLimit hφ ha⟩

/-- OFE Cauchyness coincides with `CauchySeq` in the induced metric space `AsMetric A`
(`main.tex:300-304`). -/
theorem isOfeCauchy_iff_cauchySeq {x : ℕ → A} :
    OFE.IsCauchy x ↔ CauchySeq (fun n ↦ AsMetric.mk (x n)) := by
  rw [Metric.cauchySeq_iff, OFE.isCauchy_iff]
  constructor
  · intro hx ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (2 : ℝ)⁻¹ < 1 by norm_num)
    obtain ⟨k, hk⟩ := hx n
    refine ⟨k, fun i hi j hj ↦ ?_⟩
    rw [AsMetric.dist_eq]
    exact (ofeDist_le_two_inv_pow (hk i hi j hj)).trans_lt hn
  · intro hx n
    have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
    obtain ⟨k, hk⟩ := hx ((2 : ℝ)⁻¹ ^ n) hpos
    refine ⟨k, fun i hi j hj ↦ ?_⟩
    exact ofeDist_le_two_inv_pow_iff.mp (hk i hi j hj).le

/-- OFE convergence coincides with metric-space convergence `Tendsto` in `AsMetric A`
(`main.tex:305-308`). -/
theorem ofeConvergesTo_iff_tendsto {x : ℕ → A} {a : A} :
    OFE.ConvergesTo x a ↔ Tendsto (fun n ↦ AsMetric.mk (x n)) atTop (𝓝 (AsMetric.mk a)) := by
  rw [Metric.tendsto_atTop, OFE.convergesTo_iff]
  constructor
  · intro hx ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (2 : ℝ)⁻¹ < 1 by norm_num)
    obtain ⟨k, hk⟩ := hx n
    refine ⟨k, fun i hi ↦ ?_⟩
    rw [AsMetric.dist_eq]
    exact (ofeDist_le_two_inv_pow (hk i hi)).trans_lt hn
  · intro hx n
    have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
    obtain ⟨k, hk⟩ := hx ((2 : ℝ)⁻¹ ^ n) hpos
    refine ⟨k, fun i hi ↦ ?_⟩
    exact ofeDist_le_two_inv_pow_iff.mp (hk i hi).le

/-- Metric completeness `CompleteSpace (AsMetric A)` is equivalent to OFE coherent completeness
(`main.tex:309-312`). -/
theorem completeSpace_asMetric_iff_coherentComplete :
    CompleteSpace (AsMetric A) ↔ ∀ x : ℕ → A, OFE.IsCoherent x → ∃ a : A, OFE.IsLimit x a := by
  rw [← OFE.cauchyComplete_iff_coherentComplete]
  constructor
  · intro hcomp x hx
    have hcs : CauchySeq (fun n ↦ AsMetric.mk (x n)) := isOfeCauchy_iff_cauchySeq.mp hx
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcs
    exact ⟨a.val, ofeConvergesTo_iff_tendsto.mpr ha⟩
  · intro hc
    refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    have hx : OFE.IsCauchy (fun n ↦ (u n).val) := isOfeCauchy_iff_cauchySeq.mpr hu
    obtain ⟨a, ha⟩ := hc (fun n ↦ (u n).val) hx
    exact ⟨AsMetric.mk a, ofeConvergesTo_iff_tendsto.mp ha⟩

/-- Every COFE `A` yields a `CompleteSpace` on `AsMetric A` (`main.tex:309-312`). -/
instance AsMetric.instCompleteSpace {A : Type u} [COFE A] : CompleteSpace (AsMetric A) :=
  completeSpace_asMetric_iff_coherentComplete.mpr COFE.complete

end CauchyEquivalence

section MetricContractivity

variable {A : Type u} [OFE A]

/-- A function `f : A → A` is contractive in the OFE sense if and only if its lift to
`AsMetric A` is `ContractingWith (1 / 2)` (`main.tex:327-329`). -/
theorem isContractive_iff_contractingWith {f : A → A} :
    IsContractive f ↔ ContractingWith (1 / 2 : ℝ≥0) (AsMetric.map f) := by
  rw [isContractive_iff]
  constructor
  · intro hf
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    change ofeDist (f x.val) (f y.val) ≤ ((1 / 2 : ℝ≥0) : ℝ) * ofeDist x.val y.val
    rcases ofeDist_bisected x.val y.val with h0 | ⟨n, hn⟩
    · have hxy : x.val = y.val := (ofeDist_eq_zero_iff _ _).mp h0
      rw [h0, hxy, ofeDist_self, mul_zero]
    · rw [hn]
      have heq : OFE.equiv n x.val y.val := ofeDist_le_two_inv_pow_iff.mp hn.le
      have hle : ofeDist (f x.val) (f y.val) ≤ (2 : ℝ)⁻¹ ^ (n + 1) :=
        ofeDist_le_two_inv_pow (hf n x.val y.val heq)
      calc
        ofeDist (f x.val) (f y.val) ≤ (2 : ℝ)⁻¹ ^ (n + 1) := hle
        _ = ((1 / 2 : ℝ≥0) : ℝ) * (2 : ℝ)⁻¹ ^ n := by
          rw [pow_succ']
          norm_num
  · intro hf n a b hab
    have hdist : ofeDist (f a) (f b) ≤ ((1 / 2 : ℝ≥0) : ℝ) * ofeDist a b := by
      simpa only [AsMetric.dist_eq, AsMetric.map_val] using
        hf.toLipschitzWith.dist_le_mul (AsMetric.mk a) (AsMetric.mk b)
    rw [← ofeDist_le_two_inv_pow_iff]
    have hab_d : ofeDist a b ≤ (2 : ℝ)⁻¹ ^ n := ofeDist_le_two_inv_pow hab
    calc
      ofeDist (f a) (f b) ≤ ((1 / 2 : ℝ≥0) : ℝ) * ofeDist a b := hdist
      _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * (2 : ℝ)⁻¹ ^ n := by gcongr
      _ = (2 : ℝ)⁻¹ ^ (n + 1) := by
        rw [pow_succ']
        norm_num

/-- Ultrametric distance characterization of `IsContractiveOnFixedPoints`:
`d(f a, f b) ≤ (1 / 2) * max(d(a, b), d(a, f a), d(b, f b))` (cf. `main.tex:413-424`). -/
theorem isContractiveOnFixedPoints_iff_ofeDist {f : A → A} :
    IsContractiveOnFixedPoints f ↔
      ∀ a b : A,
        ofeDist (f a) (f b) ≤
          (1 / 2 : ℝ) * max (ofeDist a b) (max (ofeDist a (f a)) (ofeDist b (f b))) := by
  rw [isContractiveOnFixedPoints_iff_partialFixedPoints]
  constructor
  · intro hf a b
    let M := max (ofeDist a b) (max (ofeDist a (f a)) (ofeDist b (f b)))
    have hM_bisect : M = 0 ∨ ∃ n : ℕ, M = (2 : ℝ)⁻¹ ^ n := by
      have h1 := ofeDist_bisected a b
      have h2 := ofeDist_bisected a (f a)
      have h3 := ofeDist_bisected b (f b)
      have hmax_bisect : ∀ {u v : ℝ},
          (u = 0 ∨ ∃ m : ℕ, u = (2 : ℝ)⁻¹ ^ m) →
          (v = 0 ∨ ∃ n : ℕ, v = (2 : ℝ)⁻¹ ^ n) →
          max u v = 0 ∨ ∃ k : ℕ, max u v = (2 : ℝ)⁻¹ ^ k := by
        rintro u v (rfl | ⟨m, rfl⟩) (rfl | ⟨n, rfl⟩)
        · left; simp
        · right; refine ⟨n, max_eq_right (by positivity)⟩
        · right; refine ⟨m, max_eq_left (by positivity)⟩
        · right
          rcases le_total m n with hmn | hnm
          · refine ⟨m, max_eq_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn)⟩
          · refine ⟨n, max_eq_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hnm)⟩
      exact hmax_bisect h1 (hmax_bisect h2 h3)
    rcases hM_bisect with hM0 | ⟨n, hMn⟩
    · have hab0 : ofeDist a b = 0 :=
        le_antisymm ((le_max_left _ _).trans hM0.le) (ofeDist_nonneg a b)
      have hab : a = b := (ofeDist_eq_zero_iff a b).mp hab0
      change ofeDist (f a) (f b) ≤ (1 / 2 : ℝ) * M
      rw [hM0, hab, ofeDist_self, mul_zero]
    · have hab : OFE.equiv n a b :=
        ofeDist_le_two_inv_pow_iff.mp ((le_max_left _ _).trans hMn.le)
      have ha : OFE.equiv n a (f a) :=
        ofeDist_le_two_inv_pow_iff.mp
          (((le_max_left _ _).trans (le_max_right _ _)).trans hMn.le)
      have hb : OFE.equiv n b (f b) :=
        ofeDist_le_two_inv_pow_iff.mp
          (((le_max_right _ _).trans (le_max_right _ _)).trans hMn.le)
      have hle : ofeDist (f a) (f b) ≤ (2 : ℝ)⁻¹ ^ (n + 1) :=
        ofeDist_le_two_inv_pow (hf n a b hab ha hb)
      calc
        ofeDist (f a) (f b) ≤ (2 : ℝ)⁻¹ ^ (n + 1) := hle
        _ = (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ n := by
          rw [pow_succ']
          norm_num
        _ = (1 / 2 : ℝ) * M := by rw [hMn]
  · intro hdist n a b hab ha hb
    rw [← ofeDist_le_two_inv_pow_iff]
    have hM : max (ofeDist a b) (max (ofeDist a (f a)) (ofeDist b (f b))) ≤ (2 : ℝ)⁻¹ ^ n :=
      max_le (ofeDist_le_two_inv_pow hab)
        (max_le (ofeDist_le_two_inv_pow ha) (ofeDist_le_two_inv_pow hb))
    calc
      ofeDist (f a) (f b)
        ≤ (1 / 2 : ℝ) * max (ofeDist a b) (max (ofeDist a (f a)) (ofeDist b (f b))) := hdist a b
      _ ≤ (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ n := by gcongr
      _ = (2 : ℝ)⁻¹ ^ (n + 1) := by
        rw [pow_succ']
        norm_num

end MetricContractivity

end Papers.arxiv_2306_01662
