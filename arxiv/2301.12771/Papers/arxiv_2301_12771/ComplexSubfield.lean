module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Camerlo and Carla Massaza, "Reducibility by polynomial functions", arXiv:2301.12771 (v1),
https://arxiv.org/abs/2301.12771 (published in Journal of Pure and Applied Algebra, 2025,
https://doi.org/10.1016/j.jpaa.2025.107907). Original paper copyright (c) 2023-2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2301_12771.Basic

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Polynomial

/-!
# Subfields of $\mathbb{C}$: Chains and Non-Linear Bireducibility

This module formalizes Section 3.1 ("Subfields of $\mathbb{C}$") of Riccardo Camerlo and
Carla Massaza, *Reducibility by polynomial functions* (`arXiv:2301.12771v1`,
`main.tex`, lines 1769–1826), proved under standard Lean axioms.
In the proof of `\label{longzchain}`, we work directly with the even-indexed annuli $h = 2n$ and
the intermediate value theorem across the intervening open gaps ($|\varphi(2n + 2) - \varphi(2n)|
\le 2$).

## Main declarations

- **Density & boundedness preservation**: `dense_subfield_complex`,
  `isBounded_image_coe_iff_of_polyReducible`, `isBounded_image_coe_iff_of_comparable`,
  `isBounded_compl_image_coe_iff_of_comparable`.
- **$\mathbb{Z}$-chain of unbounded and co-unbounded sets**: `complexAnnulus`, `zChainComplexSet`,
  `zChainSet`, `zChainSet_unbounded`, `zChainSet_compl_unbounded`, `zChainSet_preimage_sq`,
  `not_polyReducible_zChainSet_succ`, `zChainOrderEmbedding`,
  `exists_zChain_unbounded_counbounded`.
- **Non-linear polynomial bireducibility of infinite/coinfinite sets**: `evenParityAnnulusSet`,
  `oddParityAnnulusSet`, `polyBireducible_evenParity_oddParity`,
  `not_exists_linearPoly_evenParity_oddParity`,
  `exists_polyBireducible_infinite_coinfinite_not_linear`.

## Source correspondence

- Subfields of $\mathbb{C}$, density, and boundedness/co-boundedness preservation (lines
  1769–1774): `dense_subfield_complex`, `isBounded_image_coe_iff_of_polyReducible`,
  `isBounded_image_coe_iff_of_comparable`, `isBounded_compl_image_coe_iff_of_comparable`.
- `\label{longzchain}`: `complexAnnulus`, `zChainComplexSet`, `zChainSet`, `zChainSet_unbounded`,
  `zChainSet_compl_unbounded`, `zChainSet_preimage_sq`, `not_polyReducible_zChainSet_succ`,
  `zChainOrderEmbedding`, `exists_zChain_unbounded_counbounded`.
- `\label{060520221239}`: `evenParityAnnulusSet`, `oddParityAnnulusSet`,
  `polyBireducible_evenParity_oddParity`, `not_exists_linearPoly_evenParity_oddParity`,
  `exists_polyBireducible_infinite_coinfinite_not_linear`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_12771

open Polynomial Set

private lemma compl_ne_empty_of_ne_univ {α : Type*} {s : Set α} (hs : s ≠ Set.univ) : sᶜ ≠ ∅ :=
  fun h ↦ hs (Set.compl_empty_iff.mp h)

private lemma compl_ne_univ_of_ne_empty {α : Type*} {s : Set α} (hs : s ≠ ∅) : sᶜ ≠ Set.univ :=
  fun h ↦ hs (Set.compl_univ_iff.mp h)

private lemma natDegree_ne_zero_of_preimage {k : Type*} [Field k] {A B : Set k}
    (hAne : A ≠ ∅) (hAuniv : A ≠ Set.univ) {P : Polynomial k} (hP : A = P.eval ⁻¹' B) :
    P.natDegree ≠ 0 := by
  intro hd; obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hd; rw [← hc] at hP
  by_cases hcB : c ∈ B
  · exact hAuniv (by rw [hP]; ext x; simp [hcB])
  · exact hAne (by rw [hP]; ext x; simp [hcB])

/-! ### Subfields of $\mathbb{C}$, $\mathbb{Z}$-chains, and non-linear bireducibility -/

section SubfieldsComplex

/-- Every algebraically closed subfield of `ℂ` is dense in `ℂ`. -/
theorem dense_subfield_complex (k : Subfield ℂ) [IsAlgClosed k] : Dense (k : Set ℂ) := by
  have hI_mem : Complex.I ∈ k := by
    have hdeg : (Polynomial.X ^ 2 + 1 : Polynomial k).degree ≠ 0 := by
      have hnd : (Polynomial.X ^ 2 + 1 : Polynomial k).natDegree = 2 := by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp), Polynomial.natDegree_X_pow]
      have hne := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by rw [hnd]; omega)
      rw [Polynomial.degree_eq_natDegree hne, hnd]; norm_num
    obtain ⟨j, hj⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 + 1 : Polynomial k) hdeg
    have hjc : (j : ℂ) ^ 2 + 1 = 0 := by
      simpa using congrArg (fun x : k ↦ (x : ℂ))
        (by simpa [Polynomial.IsRoot.def] using hj : j ^ 2 + 1 = 0)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp
      (by rw [Complex.I_sq]; linear_combination hjc : (j : ℂ) ^ 2 = Complex.I ^ 2) with h | h
    · exact h ▸ j.2
    · exact (show Complex.I = -(j : ℂ) by linear_combination h) ▸ k.neg_mem j.2
  rw [Metric.dense_iff]; intro z r hr
  have hdQ : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ := Metric.mem_closure_iff.mp
    (hdQ.closure_eq ▸ Set.mem_univ z.re) (r / 2) (half_pos hr)
  obtain ⟨_, ⟨q, rfl⟩, hq⟩ := Metric.mem_closure_iff.mp
    (hdQ.closure_eq ▸ Set.mem_univ z.im) (r / 2) (half_pos hr)
  let w : ℂ := (p : ℂ) + (q : ℂ) * Complex.I
  refine ⟨w, ?_, k.add_mem (SubfieldClass.ratCast_mem k p)
    (k.mul_mem (SubfieldClass.ratCast_mem k q) hI_mem)⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm]
  have hdiff : z - w = ((z.re - (p : ℝ) : ℝ) : ℂ) + ((z.im - (q : ℝ) : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [w]
  have hsum_lt : dist z.re (p : ℝ) + dist z.im (q : ℝ) < r := by
    rw [← add_halves r]; exact add_lt_add hp hq
  calc
    ‖z - w‖ ≤ ‖((z.re - (p : ℝ) : ℝ) : ℂ)‖ + ‖((z.im - (q : ℝ) : ℝ) : ℂ) * Complex.I‖ :=
      hdiff ▸ norm_add_le _ _
    _ = dist z.re (p : ℝ) + dist z.im (q : ℝ) := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.dist_eq, Real.dist_eq]
    _ < r := hsum_lt

private lemma eval_coe_subfield (k : Subfield ℂ) (P : Polynomial k) (x : k) :
    ((P.eval x : k) : ℂ) = (P.map k.subtype).eval (x : ℂ) := by
  simpa [Polynomial.eval_map] using (Polynomial.hom_eval₂ P (RingHom.id k) k.subtype x)

private lemma image_coe_eval_eq (k : Subfield ℂ) (P : Polynomial k) (A : Set k) :
    ((↑) '' (P.eval '' A) : Set ℂ) = (P.map k.subtype).eval '' ((↑) '' A : Set ℂ) := by
  ext z; simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨x, hxA, rfl⟩, rfl⟩
    exact ⟨(x : ℂ), ⟨x, hxA, rfl⟩, (eval_coe_subfield k P x).symm⟩
  · rintro ⟨_, ⟨x, hxA, rfl⟩, rfl⟩
    exact ⟨P.eval x, ⟨x, hxA, rfl⟩, eval_coe_subfield k P x⟩

/-- Over an algebraically closed subfield `k` of `ℂ`, if `A ∉ {∅, Set.univ}` and
`PolyReducible A B`, then `A` is bounded in `ℂ` iff `B` is bounded in `ℂ`. -/
theorem isBounded_image_coe_iff_of_polyReducible (k : Subfield ℂ) [IsAlgClosed k]
    {A B : Set k} (hAne : A ≠ ∅) (hAuniv : A ≠ Set.univ) (hAB : PolyReducible A B) :
    Bornology.IsBounded ((↑) '' A : Set ℂ) ↔ Bornology.IsBounded ((↑) '' B : Set ℂ) := by
  obtain ⟨P, hP⟩ := hAB
  have hdeg := natDegree_ne_zero_of_preimage hAne hAuniv hP
  have himg := image_eval_eq_of_preimage_eq hdeg hP
  let Phat : Polynomial ℂ := P.map k.subtype
  have hPhat_deg : Phat.natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Subtype.coe_injective P
  have himg_coe : ((↑) '' B : Set ℂ) = Phat.eval '' ((↑) '' A : Set ℂ) :=
    himg ▸ image_coe_eval_eq k P A
  constructor
  · intro hA; rw [himg_coe]
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hA
    exact ((isCompact_closedBall 0 r).image Phat.continuous).isBounded.subset (Set.image_mono hr)
  · intro hB; obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hB
    have hdpos : 0 < Phat.degree :=
      Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero (hPhat_deg ▸ hdeg))
    refine ((Phat.isProperMap_eval hdpos).isCompact_preimage
      (isCompact_closedBall 0 r)).isBounded.subset fun _ ⟨x, hxA, hx⟩ ↦ ?_
    subst hx; rw [Set.mem_preimage, ← eval_coe_subfield k P x]
    exact hr ⟨P.eval x, himg ▸ ⟨x, hxA, rfl⟩, rfl⟩

/-- Over an algebraically closed subfield `k` of `ℂ`, boundedness in `ℂ` is preserved under
`≤_p`-comparability among subsets `A, B ∉ {∅, Set.univ}`. -/
theorem isBounded_image_coe_iff_of_comparable (k : Subfield ℂ) [IsAlgClosed k]
    {A B : Set k} (hAne : A ≠ ∅) (hAuniv : A ≠ Set.univ) (hBne : B ≠ ∅) (hBuniv : B ≠ Set.univ)
    (hcomp : PolyReducible A B ∨ PolyReducible B A) :
    Bornology.IsBounded ((↑) '' A : Set ℂ) ↔ Bornology.IsBounded ((↑) '' B : Set ℂ) :=
  hcomp.elim (isBounded_image_coe_iff_of_polyReducible k hAne hAuniv)
    fun h ↦ (isBounded_image_coe_iff_of_polyReducible k hBne hBuniv h).symm

/-- Over an algebraically closed subfield `k` of `ℂ`, boundedness of complements in `ℂ` is
preserved under `≤_p`-comparability among subsets `A, B ∉ {∅, Set.univ}`. -/
theorem isBounded_compl_image_coe_iff_of_comparable (k : Subfield ℂ) [IsAlgClosed k]
    {A B : Set k} (hAne : A ≠ ∅) (hAuniv : A ≠ Set.univ) (hBne : B ≠ ∅) (hBuniv : B ≠ Set.univ)
    (hcomp : PolyReducible A B ∨ PolyReducible B A) :
    Bornology.IsBounded ((↑) '' Aᶜ : Set ℂ) ↔ Bornology.IsBounded ((↑) '' Bᶜ : Set ℂ) :=
  isBounded_image_coe_iff_of_comparable k (compl_ne_empty_of_ne_univ hAuniv)
    (compl_ne_univ_of_ne_empty hAne) (compl_ne_empty_of_ne_univ hBuniv)
    (compl_ne_univ_of_ne_empty hBne) (by simpa only [polyReducible_compl_iff] using hcomp)

/-- The complex annulus
$\mathcal{C}_n^m = \{x \in \mathbb{C} \mid n^{2^m} \le |x| \le (n+1)^{2^m}\}$. -/
def complexAnnulus (n : ℕ) (m : ℤ) : Set ℂ :=
  {x : ℂ | (n : ℝ) ^ ((2 : ℝ) ^ m) ≤ ‖x‖ ∧ ‖x‖ ≤ ((n + 1 : ℕ) : ℝ) ^ ((2 : ℝ) ^ m)}

lemma complexAnnulus_def (n : ℕ) (m : ℤ) :
    complexAnnulus n m = {x : ℂ | (n : ℝ) ^ ((2 : ℝ) ^ m) ≤ ‖x‖ ∧
      ‖x‖ ≤ ((n + 1 : ℕ) : ℝ) ^ ((2 : ℝ) ^ m)} := rfl

@[simp, grind =]
lemma mem_complexAnnulus_iff {n : ℕ} {m : ℤ} {x : ℂ} :
    x ∈ complexAnnulus n m ↔
      (n : ℝ) ^ ((2 : ℝ) ^ m) ≤ ‖x‖ ∧ ‖x‖ ≤ ((n + 1 : ℕ) : ℝ) ^ ((2 : ℝ) ^ m) := Iff.rfl

/-- The union $C_m = \bigcup_{n \in \mathbb{N}} \mathcal{C}_{2n}^m \subseteq \mathbb{C}$. -/
def zChainComplexSet (m : ℤ) : Set ℂ := ⋃ n : ℕ, complexAnnulus (2 * n) m

lemma zChainComplexSet_def (m : ℤ) : zChainComplexSet m = ⋃ n : ℕ, complexAnnulus (2 * n) m := rfl

@[simp, grind =]
lemma mem_zChainComplexSet_iff {m : ℤ} {x : ℂ} :
    x ∈ zChainComplexSet m ↔ ∃ n : ℕ, x ∈ complexAnnulus (2 * n) m := by simp [zChainComplexSet_def]

/-- The subset $A_m = C_m \cap k$ of a subfield $k \subseteq \mathbb{C}$. -/
def zChainSet (k : Subfield ℂ) (m : ℤ) : Set k := ((↑) : k → ℂ) ⁻¹' zChainComplexSet m

lemma zChainSet_def (k : Subfield ℂ) (m : ℤ) :
    zChainSet k m = ((↑) : k → ℂ) ⁻¹' zChainComplexSet m := rfl

@[simp, grind =]
lemma mem_zChainSet_iff {k : Subfield ℂ} {m : ℤ} {x : k} :
    x ∈ zChainSet k m ↔ (x : ℂ) ∈ zChainComplexSet m := Iff.rfl

private lemma rpow_two_zpow_pos (m : ℤ) : 0 < (2 : ℝ) ^ m := by positivity

private lemma nat_rpow_strictMono (m : ℤ) {a b : ℕ} (h : a < b) :
    (a : ℝ) ^ ((2 : ℝ) ^ m) < (b : ℝ) ^ ((2 : ℝ) ^ m) :=
  Real.rpow_lt_rpow (Nat.cast_nonneg a) (by exact_mod_cast h) (rpow_two_zpow_pos m)

private lemma nat_rpow_mono (m : ℤ) {a b : ℕ} (h : a ≤ b) :
    (a : ℝ) ^ ((2 : ℝ) ^ m) ≤ (b : ℝ) ^ ((2 : ℝ) ^ m) :=
  Real.rpow_le_rpow (Nat.cast_nonneg a) (by exact_mod_cast h) (rpow_two_zpow_pos m).le

private lemma tendsto_nat_rpow_two_zpow_atTop (m : ℤ) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) ^ m)) Filter.atTop Filter.atTop :=
  (tendsto_rpow_atTop (rpow_two_zpow_pos m)).comp tendsto_natCast_atTop_atTop

private lemma isConnected_annulus {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) :
    IsConnected {x : ℂ | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂} := by
  let S : Set (ℝ × ℂ) := Set.Icc r₁ r₂ ×ˢ Metric.sphere (0 : ℂ) 1
  let f : ℝ × ℂ → ℂ := fun p ↦ (p.1 : ℂ) * p.2
  have himg : f '' S = {x : ℂ | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂} := by
    ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists, f]
    constructor
    · rintro ⟨t, u, ⟨ht, hu⟩, rfl⟩
      rw [Metric.mem_sphere, dist_zero_right] at hu
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr₁.trans ht.1), hu, mul_one]; exact ht
    · rintro ⟨hx1, hx2⟩; by_cases hx0 : x = 0
      · subst hx0
        exact ⟨0, 1, ⟨⟨by simpa using hx1, by simpa using hx2⟩, by simp⟩, by simp⟩
      · have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        refine ⟨‖x‖, x / (‖x‖ : ℂ), ⟨⟨hx1, hx2⟩, ?_⟩, ?_⟩
        · rw [Metric.mem_sphere, dist_zero_right, norm_div, Complex.norm_real,
            Real.norm_of_nonneg hp.le, div_self hp.ne']
        · simp [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')]
  rw [← himg]
  have hsph : IsConnected (Metric.sphere (0 : ℂ) 1) := by
    have himg' : (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I)) '' Set.univ =
        Metric.sphere (0 : ℂ) 1 := by
      ext z; simp only [Set.mem_image, Set.mem_univ, true_and, Metric.mem_sphere, dist_zero_right]
      exact ⟨fun ⟨θ, hθ⟩ ↦ hθ ▸ Complex.norm_exp_ofReal_mul_I θ, fun hz ↦
        ⟨Complex.arg z, by simpa [hz] using Complex.norm_mul_exp_arg_mul_I z⟩⟩
    rw [← himg']
    exact isConnected_univ.image _
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).continuousOn
  exact ((isConnected_Icc hr).prod hsph).image f
    ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd).continuousOn

private lemma isConnected_subset_annulus_of_cut {ι : Type*} {a b : ι → ℝ} {S : Set ℂ}
    (hSconn : IsConnected S) (hSsub : S ⊆ ⋃ i, {w : ℂ | a i ≤ ‖w‖ ∧ ‖w‖ ≤ b i})
    {i : ι} {lo hi : ℝ} (hlo : lo < a i) (hhi : b i < hi)
    (hsep : ∀ j ≠ i, b j < lo ∨ hi < a j) (hz₀_in : ∃ z₀ ∈ S, a i ≤ ‖z₀‖ ∧ ‖z₀‖ ≤ b i) :
    S ⊆ {w : ℂ | a i ≤ ‖w‖ ∧ ‖w‖ ≤ b i} := by
  obtain ⟨z₀, hz₀S, hz₀⟩ := hz₀_in
  have hno : ∀ w ∈ S, ‖w‖ ≠ lo ∧ ‖w‖ ≠ hi := fun w hw ↦ by
    rcases Set.mem_iUnion.mp (hSsub hw) with ⟨j, hj⟩
    by_cases hji : j = i
    · subst hji; constructor <;> linarith [hj.1, hj.2]
    · rcases hsep j hji with hlt | hgt <;> constructor <;> linarith [hj.1, hj.2]
  have hU_hi : S ⊆ {w : ℂ | ‖w‖ < hi} := hSconn.isPreconnected.subset_left_of_subset_union
    (isOpen_lt continuous_norm continuous_const) (isOpen_lt continuous_const continuous_norm)
    (Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ absurd h1 (not_lt_of_gt h2))
    (fun w hw ↦ (lt_or_gt_of_ne (hno w hw).2).imp id id) ⟨z₀, hz₀S, lt_of_le_of_lt hz₀.2 hhi⟩
  have hU_lo : S ⊆ {w : ℂ | lo < ‖w‖} := hSconn.isPreconnected.subset_right_of_subset_union
    (isOpen_lt continuous_norm continuous_const) (isOpen_lt continuous_const continuous_norm)
    (Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ absurd h1 (not_lt_of_gt h2))
    (fun w hw ↦ (lt_or_gt_of_ne (hno w hw).1).imp id id) ⟨z₀, hz₀S, lt_of_lt_of_le hlo hz₀.1⟩
  intro w hw; rcases Set.mem_iUnion.mp (hSsub hw) with ⟨j, hj⟩
  by_cases hji : j = i
  · exact hji ▸ hj
  · have h1 : lo < ‖w‖ := hU_lo hw; have h2 : ‖w‖ < hi := hU_hi hw
    rcases hsep j hji with hlt | hgt <;> linarith [hj.1, hj.2]

private lemma isClosed_zChainComplexSet (m : ℤ) : IsClosed (zChainComplexSet m) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]; intro x hx
  have hpow := (tendsto_nat_rpow_two_zpow_atTop m).comp
    (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩ :
      Filter.Tendsto (fun n : ℕ ↦ 2 * n) Filter.atTop Filter.atTop)
  obtain ⟨N, hN⟩ := (hpow.eventually_gt_atTop (‖x‖ + 1)).exists
  refine ⟨(⋃ n < N, complexAnnulus (2 * n) m)ᶜ ∩ Metric.ball x 1, ?_, ?_, ?_⟩
  · intro y hy hy_mem; rcases mem_zChainComplexSet_iff.mp hy_mem with ⟨n, hn⟩
    rcases lt_or_ge n N with hlt | hge
    · exact hy.1 (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨hlt, hn⟩⟩)
    · have hd : ‖y - x‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hy.2
      have hy_lt : ‖y‖ < ‖x‖ + 1 := calc
        ‖y‖ = ‖x + (y - x)‖ := by ring_nf
        _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le _ _
        _ < ‖x‖ + 1 := add_lt_add_right hd _
      have hN' : ‖x‖ + 1 < ((2 * N : ℕ) : ℝ) ^ ((2 : ℝ) ^ m) := hN
      have := nat_rpow_mono m (by omega : 2 * N ≤ 2 * n); linarith [hn.1]
  · refine IsOpen.inter ?_ Metric.isOpen_ball; rw [isOpen_compl_iff]
    exact (Set.finite_lt_nat N).isClosed_biUnion fun _ _ ↦
      (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
  · refine ⟨fun hx_in ↦ ?_, Metric.mem_ball_self zero_lt_one⟩
    rcases Set.mem_iUnion.mp hx_in with ⟨n, hn⟩; rcases Set.mem_iUnion.mp hn with ⟨_, hnx⟩
    exact hx (mem_zChainComplexSet_iff.mpr ⟨n, hnx⟩)

private lemma dense_interior_annulus {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂) :
    {x : ℂ | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂} ⊆ closure {x : ℂ | r₁ < ‖x‖ ∧ ‖x‖ < r₂} := by
  intro x hx; rw [Metric.mem_closure_iff]; intro ε hε
  by_cases hx0 : x = 0
  · subst hx0; have hr₁_eq : r₁ = 0 := le_antisymm (by simpa using hx.1) hr₁
    let t : ℝ := min (r₂ / 2) (ε / 2)
    have ht_pos : 0 < t := lt_min (half_pos (by linarith)) (half_pos hε)
    refine ⟨(t : ℂ), ⟨?_, ?_⟩, ?_⟩
    · rw [Complex.norm_real, Real.norm_of_nonneg ht_pos.le]; linarith
    · rw [Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self (by linarith))
    · rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      exact (min_le_right _ _).trans_lt (half_lt_self hε)
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let δ : ℝ := min ((r₂ - r₁) / 3) (ε / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (half_pos hε)
    let t : ℝ := if ‖x‖ ≤ (r₁ + r₂) / 2 then ‖x‖ + δ else ‖x‖ - δ
    have ht_mem : r₁ < t ∧ t < r₂ := by
      have : δ ≤ (r₂ - r₁) / 3 := min_le_left _ _
      dsimp only [t]; split_ifs <;> constructor <;> linarith [hx.1, hx.2]
    have ht_pos : 0 < t := lt_of_le_of_lt hr₁ ht_mem.1
    let y : ℂ := ((t / ‖x‖ : ℝ) : ℂ) * x
    refine ⟨y, ?_, ?_⟩
    · have hy_norm : ‖y‖ = t := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg ht_pos.le hx_pos.le),
          div_mul_cancel₀ _ hx_pos.ne']
      exact ⟨hy_norm ▸ ht_mem.1, hy_norm ▸ ht_mem.2⟩
    · rw [dist_eq_norm, show x - y = ((1 - t / ‖x‖ : ℝ) : ℂ) * x by simp [y, sub_mul],
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      have hmul : |t / ‖x‖ - 1| * ‖x‖ = |t - ‖x‖| := by
        calc
          |t / ‖x‖ - 1| * ‖x‖ = |t / ‖x‖ - 1| * |‖x‖| := by rw [abs_of_pos hx_pos]
          _ = |(t / ‖x‖ - 1) * ‖x‖| := (abs_mul _ _).symm
          _ = |t - ‖x‖| := by rw [sub_mul, div_mul_cancel₀ _ hx_pos.ne', one_mul]
      have htdiff : |t - ‖x‖| = δ := by
        dsimp only [t]; split_ifs
        · simpa using abs_of_pos hδ_pos
        · simpa using abs_of_neg (neg_lt_zero.mpr hδ_pos)
      rw [hmul, htdiff]; exact (min_le_right _ _).trans_lt (half_lt_self hε)

private lemma exists_mem_k_in_open_annulus (k : Subfield ℂ) [IsAlgClosed k]
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂) : ∃ x : k, r₁ < ‖(x : ℂ)‖ ∧ ‖(x : ℂ)‖ < r₂ := by
  let U : Set ℂ := {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂}
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hUne : U.Nonempty := ⟨(((r₁ + r₂) / 2 : ℝ) : ℂ), by
    rw [Set.mem_ofPred_eq, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    constructor <;> linarith⟩
  obtain ⟨z, hzU, hzk⟩ := (dense_subfield_complex k).inter_open_nonempty U hUo hUne
  exact ⟨⟨z, hzk⟩, hzU.1, hzU.2⟩

private lemma closure_zChainSet_eq (k : Subfield ℂ) [IsAlgClosed k] (m : ℤ) :
    closure ((↑) '' zChainSet k m : Set ℂ) = zChainComplexSet m := by
  refine le_antisymm ((isClosed_zChainComplexSet m).closure_subset_iff.mpr
    fun _ ⟨x, hx, hxe⟩ ↦ hxe ▸ hx) fun x hx ↦ ?_
  rcases mem_zChainComplexSet_iff.mp hx with ⟨n, hn⟩
  let U : Set ℂ := {y : ℂ | ((2 * n : ℕ) : ℝ) ^ ((2 : ℝ) ^ m) < ‖y‖ ∧
    ‖y‖ < ((2 * n + 1 : ℕ) : ℝ) ^ ((2 : ℝ) ^ m)}
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hdense_U : U ⊆ closure (U ∩ (k : Set ℂ)) := fun y hyU ↦
    Metric.mem_closure_iff.mpr fun ε hε ↦ by
      obtain ⟨z, hzU, hzk⟩ := (dense_subfield_complex k).inter_open_nonempty
        (U ∩ Metric.ball y ε) (hUo.inter Metric.isOpen_ball) ⟨y, hyU, Metric.mem_ball_self hε⟩
      exact ⟨z, ⟨hzU.1, hzk⟩, dist_comm z y ▸ Metric.mem_ball.mp hzU.2⟩
  have hsub : U ∩ (k : Set ℂ) ⊆ ((↑) '' zChainSet k m : Set ℂ) := by
    rintro y ⟨⟨h1, h2⟩, hyk⟩
    exact ⟨⟨y, hyk⟩, mem_zChainSet_iff.mpr (mem_zChainComplexSet_iff.mpr ⟨n, h1.le, h2.le⟩), rfl⟩
  exact closure_mono hsub (closure_minimal hdense_U isClosed_closure
    (dense_interior_annulus (by positivity) (nat_rpow_strictMono m (by omega)) hn))

private lemma unbounded_of_forall_gt {k : Subfield ℂ} {S : Set k}
    (h : ∀ R : ℝ, ∃ x ∈ S, R < ‖(x : ℂ)‖) : ¬ Bornology.IsBounded ((↑) '' S : Set ℂ) := by
  intro hbd; obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hbd
  obtain ⟨x, hxS, hxR⟩ := h R
  have hle : ‖(x : ℂ)‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR ⟨x, hxS, rfl⟩
  linarith

/-- Each `zChainSet k m` is unbounded in `ℂ`. -/
theorem zChainSet_unbounded (k : Subfield ℂ) [IsAlgClosed k] (m : ℤ) :
    ¬ Bornology.IsBounded ((↑) '' zChainSet k m : Set ℂ) := unbounded_of_forall_gt fun R ↦ by
  have hpow := (tendsto_nat_rpow_two_zpow_atTop m).comp
    (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩ :
      Filter.Tendsto (fun n : ℕ ↦ 2 * n) Filter.atTop Filter.atTop)
  obtain ⟨n, hn⟩ := (hpow.eventually_gt_atTop (max R 0)).exists
  obtain ⟨x, hx1, hx2⟩ := exists_mem_k_in_open_annulus k (by positivity)
    (nat_rpow_strictMono m (by omega : 2 * n < 2 * n + 1))
  exact ⟨x, mem_zChainSet_iff.mpr (mem_zChainComplexSet_iff.mpr ⟨n, hx1.le, hx2.le⟩),
    lt_of_le_of_lt (le_max_left R 0) (hn.trans hx1)⟩

/-- Each complement `(zChainSet k m)ᶜ` is unbounded in `ℂ`. -/
theorem zChainSet_compl_unbounded (k : Subfield ℂ) [IsAlgClosed k] (m : ℤ) :
    ¬ Bornology.IsBounded ((↑) '' (zChainSet k m)ᶜ : Set ℂ) := unbounded_of_forall_gt fun R ↦ by
  have hpow := (tendsto_nat_rpow_two_zpow_atTop m).comp
    (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩ :
      Filter.Tendsto (fun n : ℕ ↦ 2 * n + 1) Filter.atTop Filter.atTop)
  obtain ⟨n, hn⟩ := (hpow.eventually_gt_atTop (max R 0)).exists
  obtain ⟨x, hx1, hx2⟩ := exists_mem_k_in_open_annulus k (by positivity)
    (nat_rpow_strictMono m (by omega : 2 * n + 1 < 2 * n + 2))
  refine ⟨x, fun hxA ↦ ?_, lt_of_le_of_lt (le_max_left R 0) (hn.trans hx1)⟩
  rcases mem_zChainComplexSet_iff.mp (mem_zChainSet_iff.mp hxA) with ⟨j, hj⟩
  rcases le_or_gt j n with hle | hgt
  · have := nat_rpow_mono m (by omega : 2 * j + 1 ≤ 2 * n + 1); linarith [hj.2]
  · have := nat_rpow_mono m (by omega : 2 * n + 2 ≤ 2 * j); linarith [hj.1]

private lemma mem_complexAnnulus_sq_iff (n : ℕ) (m : ℤ) (x : ℂ) :
    x ∈ complexAnnulus n m ↔ x ^ 2 ∈ complexAnnulus n (m + 1) := by
  simp only [mem_complexAnnulus_iff, norm_pow]
  have h2m : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ m * 2 := by rw [zpow_add₀ two_ne_zero, zpow_one]
  have h1 : (n : ℝ) ^ ((2 : ℝ) ^ (m + 1)) = ((n : ℝ) ^ ((2 : ℝ) ^ m)) ^ (2 : ℕ) := by
    rw [h2m, Real.rpow_mul (by positivity)]; norm_cast
  have h2 : ((n + 1 : ℕ) : ℝ) ^ ((2 : ℝ) ^ (m + 1)) =
      (((n + 1 : ℕ) : ℝ) ^ ((2 : ℝ) ^ m)) ^ (2 : ℕ) := by
    rw [h2m, Real.rpow_mul (by positivity)]; norm_cast
  rw [h1, h2]
  have hn1 : 0 ≤ (n : ℝ) ^ ((2 : ℝ) ^ m) := by positivity
  have hn2 : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ ((2 : ℝ) ^ m) := by positivity
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
  exact ⟨fun ⟨ha, hb⟩ ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨ha, hb⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩

/-- `zChainSet k m` reduces to `zChainSet k (m + 1)` via $P(X) = X^2$. -/
theorem zChainSet_preimage_sq (k : Subfield ℂ) (m : ℤ) :
    zChainSet k m = (Polynomial.X ^ 2 : Polynomial k).eval ⁻¹' zChainSet k (m + 1) := by
  ext x; simp only [mem_zChainSet_iff, Set.mem_preimage, Polynomial.eval_pow, Polynomial.eval_X,
    SubmonoidClass.coe_pow, mem_zChainComplexSet_iff]
  exact exists_congr fun n ↦ mem_complexAnnulus_sq_iff (2 * n) m (x : ℂ)

private lemma poly_norm_eval_lower_bound (P : Polynomial ℂ) (hP : 1 ≤ P.natDegree) :
    ∃ R : ℝ, 1 ≤ R ∧
      ∀ z : ℂ, R ≤ ‖z‖ → (‖P.leadingCoeff‖ / 2) * ‖z‖ ^ P.natDegree ≤ ‖P.eval z‖ := by
  let γ := P.natDegree
  have hc_pos : 0 < ‖P.leadingCoeff‖ := norm_pos_iff.mpr
    (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt (n := 0) hP))
  let M : ℝ := ∑ i ∈ P.eraseLead.support, ‖P.eraseLead.coeff i‖
  refine ⟨max 1 (2 * M / ‖P.leadingCoeff‖), le_max_left _ _, fun z hz ↦ ?_⟩
  have hz1 : 1 ≤ ‖z‖ := (le_max_left _ _).trans hz
  have hzM : 2 * M / ‖P.leadingCoeff‖ ≤ ‖z‖ := (le_max_right _ _).trans hz
  have hdecomp : P.eval z = P.eraseLead.eval z + P.leadingCoeff * z ^ γ := by
    have h := congrArg (fun p : Polynomial ℂ ↦ p.eval z) (Polynomial.eraseLead_add_C_mul_X_pow P)
    simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, γ] using h.symm
  have herase_le : ‖P.eraseLead.eval z‖ ≤ M * ‖z‖ ^ (γ - 1) := by
    rw [Polynomial.eval_eq_sum]
    calc
      ‖∑ i ∈ P.eraseLead.support, P.eraseLead.coeff i * z ^ i‖
          ≤ ∑ i ∈ P.eraseLead.support, ‖P.eraseLead.coeff i * z ^ i‖ := norm_sum_le _ _
      _ = ∑ i ∈ P.eraseLead.support, ‖P.eraseLead.coeff i‖ * ‖z‖ ^ i := by
          simp only [norm_mul, norm_pow]
      _ ≤ ∑ i ∈ P.eraseLead.support, ‖P.eraseLead.coeff i‖ * ‖z‖ ^ (γ - 1) :=
          Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1
            ((Polynomial.le_natDegree_of_mem_supp i hi).trans P.eraseLead_natDegree_le))
            (norm_nonneg _)
      _ = M * ‖z‖ ^ (γ - 1) := (Finset.sum_mul _ _ _).symm
  have hM_mul : M * ‖z‖ ^ (γ - 1) ≤ (‖P.leadingCoeff‖ / 2) * ‖z‖ ^ γ := by
    rw [show ‖z‖ ^ γ = ‖z‖ ^ (γ - 1) * ‖z‖ by
      conv_lhs => rw [show γ = (γ - 1) + 1 by omega, pow_succ]]
    have hM_le : M ≤ (‖P.leadingCoeff‖ / 2) * ‖z‖ := by
      have := (div_le_iff₀ hc_pos).mp hzM; linarith
    calc
      M * ‖z‖ ^ (γ - 1) ≤ ((‖P.leadingCoeff‖ / 2) * ‖z‖) * ‖z‖ ^ (γ - 1) :=
        mul_le_mul_of_nonneg_right hM_le (pow_nonneg (norm_nonneg z) _)
      _ = (‖P.leadingCoeff‖ / 2) * (‖z‖ ^ (γ - 1) * ‖z‖) := by ring
  have htri : ‖P.leadingCoeff * z ^ γ‖ ≤ ‖P.eval z‖ + ‖P.eraseLead.eval z‖ := calc
    ‖P.leadingCoeff * z ^ γ‖ = ‖P.eval z - P.eraseLead.eval z‖ := by rw [hdecomp]; ring_nf
    _ ≤ ‖P.eval z‖ + ‖P.eraseLead.eval z‖ := norm_sub_le _ _
  rw [norm_mul, norm_pow] at htri; linarith

private lemma zChain_succ_step_le (k : Subfield ℂ) [IsAlgClosed k] {m : ℤ} {Q : Polynomial k}
    (hQ : zChainSet k (m + 1) = Q.eval ⁻¹' zChainSet k m) {ψ : ℕ → ℕ}
    (hψ : ∀ n : ℕ, (Q.map k.subtype).eval '' complexAnnulus (2 * n) (m + 1) ⊆
      complexAnnulus (2 * ψ n) m) (n : ℕ) : ψ (n + 1) ≤ ψ n + 1 := by
  let Qhat : Polynomial ℂ := Q.map k.subtype
  by_contra hgt; push Not at hgt
  let r₁ : ℝ := ((2 * n + 1 : ℕ) : ℝ) ^ ((2 : ℝ) ^ (m + 1))
  let r₂ : ℝ := ((2 * n + 2 : ℕ) : ℝ) ^ ((2 : ℝ) ^ (m + 1))
  have hr_lt : r₁ < r₂ := nat_rpow_strictMono (m + 1) (by omega)
  have hval1 : ‖Qhat.eval (r₁ : ℂ)‖ ≤ ((2 * ψ n + 1 : ℕ) : ℝ) ^ ((2 : ℝ) ^ m) :=
    (hψ n ⟨(r₁ : ℂ), by
      rw [mem_complexAnnulus_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact ⟨nat_rpow_mono (m + 1) (by omega), le_rfl⟩, rfl⟩).2
  have hval2 : ((2 * ψ (n + 1) : ℕ) : ℝ) ^ ((2 : ℝ) ^ m) ≤ ‖Qhat.eval (r₂ : ℂ)‖ :=
    (hψ (n + 1) ⟨(r₂ : ℂ), by
      rw [mem_complexAnnulus_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact ⟨nat_rpow_mono (m + 1) (by omega), nat_rpow_mono (m + 1) (by omega)⟩, rfl⟩).1
  let y : ℝ := (((2 * (ψ n + 1) : ℕ) : ℝ) ^ ((2 : ℝ) ^ m) +
    ((2 * (ψ n + 1) + 1 : ℕ) : ℝ) ^ ((2 : ℝ) ^ m)) / 2
  have hy_lo := nat_rpow_strictMono m (by omega : 2 * (ψ n + 1) < 2 * (ψ n + 1) + 1)
  have hy_in : ((2 * (ψ n + 1) : ℕ) : ℝ) ^ ((2 : ℝ) ^ m) < y ∧
      y < ((2 * (ψ n + 1) + 1 : ℕ) : ℝ) ^ ((2 : ℝ) ^ m) :=
    ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
  have hy1 := (nat_rpow_strictMono m (by omega : 2 * ψ n + 1 < 2 * (ψ n + 1))).trans hy_in.1
  have hy2 := hy_in.2.trans_le (nat_rpow_mono m (by omega : 2 * (ψ n + 1) + 1 ≤ 2 * ψ (n + 1)))
  obtain ⟨t, ht, hty⟩ := intermediate_value_Icc hr_lt.le
    (Qhat.continuous.comp Complex.continuous_ofReal).norm.continuousOn
    ⟨hval1.trans hy1.le, hy2.le.trans hval2⟩
  dsimp only [Function.comp_def] at hty
  have ht_lt : r₁ < t ∧ t < r₂ :=
    ⟨lt_of_le_of_ne ht.1 (by rintro rfl; linarith [hty]),
     lt_of_le_of_ne ht.2 (by rintro rfl; linarith [hty])⟩
  let W : Set ℂ := {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} ∩
    Qhat.eval ⁻¹' {w : ℂ | ((2 * (ψ n + 1) : ℕ) : ℝ) ^ ((2 : ℝ) ^ m) < ‖w‖ ∧
      ‖w‖ < ((2 * (ψ n + 1) + 1 : ℕ) : ℝ) ^ ((2 : ℝ) ^ m)}
  have hWo : IsOpen W := ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)).inter (((isOpen_lt continuous_const
    continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).preimage Qhat.continuous)
  have hWne : W.Nonempty := ⟨(t : ℂ), by
    rw [Set.mem_ofPred_eq, Complex.norm_real,
      Real.norm_of_nonneg (lt_trans (by positivity) ht_lt.1).le]
    exact ht_lt, by simpa only [Set.mem_preimage, Set.mem_ofPred_eq, hty] using hy_in⟩
  obtain ⟨w, hwW, hwk⟩ := (dense_subfield_complex k).inter_open_nonempty W hWo hWne
  have hwk_not : (⟨w, hwk⟩ : k) ∉ zChainSet k (m + 1) := fun hmem ↦ by
    rcases mem_zChainComplexSet_iff.mp (mem_zChainSet_iff.mp hmem) with ⟨j, hj⟩
    rcases le_or_gt j n with hle | hgt'
    · have := nat_rpow_mono (m + 1) (by omega : 2 * j + 1 ≤ 2 * n + 1); linarith [hj.2, hwW.1.1]
    · have := nat_rpow_mono (m + 1) (by omega : 2 * n + 2 ≤ 2 * j); linarith [hj.1, hwW.1.2]
  have hwk_mem : (⟨w, hwk⟩ : k) ∈ zChainSet k (m + 1) := by
    rw [hQ, Set.mem_preimage, mem_zChainSet_iff, eval_coe_subfield, mem_zChainComplexSet_iff]
    exact ⟨ψ n + 1, hwW.2.1.le, hwW.2.2.le⟩
  exact hwk_not hwk_mem

/-- `zChainSet k (m + 1)` does not polynomially reduce to `zChainSet k m`. -/
theorem not_polyReducible_zChainSet_succ (k : Subfield ℂ) [IsAlgClosed k] (m : ℤ) :
    ¬ PolyReducible (zChainSet k (m + 1)) (zChainSet k m) := by
  rintro ⟨Q, hQ⟩
  have hne : zChainSet k (m + 1) ≠ ∅ := fun h ↦ zChainSet_unbounded k (m + 1) (by rw [h]; simp)
  have huniv : zChainSet k (m + 1) ≠ Set.univ := fun h ↦
    zChainSet_compl_unbounded k (m + 1) (by rw [h, compl_univ]; simp)
  have hQdeg := natDegree_ne_zero_of_preimage hne huniv hQ
  let Qhat : Polynomial ℂ := Q.map k.subtype
  have hQhat_deg : Qhat.natDegree = Q.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Subtype.coe_injective Q
  have himg_coe : ((↑) '' zChainSet k m : Set ℂ) =
      Qhat.eval '' ((↑) '' zChainSet k (m + 1) : Set ℂ) :=
    (image_eval_eq_of_preimage_eq hQdeg hQ) ▸ image_coe_eval_eq k Q (zChainSet k (m + 1))
  have hC_eq : Qhat.eval '' zChainComplexSet (m + 1) = zChainComplexSet m := le_antisymm
    (by rw [← closure_zChainSet_eq k (m + 1), ← closure_zChainSet_eq k m, himg_coe]
        exact image_closure_subset_closure_image Qhat.continuous)
    (by rw [← closure_zChainSet_eq k m]
        refine closure_minimal ?_ (Qhat.isClosedMap_eval _ (isClosed_zChainComplexSet (m + 1)))
        rw [himg_coe]
        exact Set.image_mono (subset_closure.trans (closure_zChainSet_eq k (m + 1)).le))
  have hconn_ann : ∀ n : ℕ, ∃ l : ℕ,
      Qhat.eval '' complexAnnulus (2 * n) (m + 1) ⊆ complexAnnulus (2 * l) m := fun n ↦ by
    have hconn : IsConnected (Qhat.eval '' complexAnnulus (2 * n) (m + 1)) :=
      (isConnected_annulus (by positivity) (nat_rpow_mono (m + 1) (by omega))).image
        Qhat.eval Qhat.continuous.continuousOn
    have hsubC : Qhat.eval '' complexAnnulus (2 * n) (m + 1) ⊆ zChainComplexSet m :=
      hC_eq ▸ Set.image_mono (Set.subset_iUnion (fun i ↦ complexAnnulus (2 * i) (m + 1)) n)
    obtain ⟨z₀, hz₀⟩ := hconn.nonempty
    rcases mem_zChainComplexSet_iff.mp (hsubC hz₀) with ⟨l, hl⟩
    refine ⟨l, isConnected_subset_annulus_of_cut hconn hsubC (i := l)
      (lo := if l = 0 then -1 else (((2 * (l - 1) + 1 : ℕ) : ℝ) ^ ((2 : ℝ) ^ m) +
        ((2 * l : ℕ) : ℝ) ^ ((2 : ℝ) ^ m)) / 2)
      (hi := (((2 * l + 1 : ℕ) : ℝ) ^ ((2 : ℝ) ^ m) +
        ((2 * (l + 1) : ℕ) : ℝ) ^ ((2 : ℝ) ^ m)) / 2) ?_ ?_ ?_ ⟨z₀, hz₀, hl⟩⟩
    · split_ifs with hl0
      · subst hl0; simp [Real.zero_rpow (rpow_two_zpow_pos m).ne']
      · have hlt := nat_rpow_strictMono m (by omega : 2 * (l - 1) + 1 < 2 * l); linarith
    · have hlt := nat_rpow_strictMono m (by omega : 2 * l + 1 < 2 * (l + 1)); linarith
    · intro j hji; rcases lt_or_gt_of_ne hji with hlt | hgt
      · left; split_ifs with hl0
        · omega
        · have hj1 := nat_rpow_mono m (by omega : 2 * j + 1 ≤ 2 * (l - 1) + 1)
          have hlt' := nat_rpow_strictMono m (by omega : 2 * (l - 1) + 1 < 2 * l); linarith
      · right; have hj1 := nat_rpow_mono m (by omega : 2 * (l + 1) ≤ 2 * j)
        have hlt' := nat_rpow_strictMono m (by omega : 2 * l + 1 < 2 * (l + 1)); linarith
  choose ψ hψ using hconn_ann
  have hzero : ∃ n₀ : ℕ, ψ n₀ = 0 := by
    have h0C : (0 : ℂ) ∈ zChainComplexSet m := mem_zChainComplexSet_iff.mpr
      ⟨0, by simp [Real.zero_rpow (rpow_two_zpow_pos m).ne']⟩
    rw [← hC_eq] at h0C; rcases h0C with ⟨x, hxC, hx0⟩
    rcases mem_zChainComplexSet_iff.mp hxC with ⟨n₀, hn₀⟩
    refine ⟨n₀, ?_⟩; by_contra hpos
    have hlow : 1 < ((2 * ψ n₀ : ℕ) : ℝ) ^ ((2 : ℝ) ^ m) := by
      simpa [Real.one_rpow] using nat_rpow_strictMono m (by omega : 1 < 2 * ψ n₀)
    have := (hψ n₀ ⟨x, hn₀, hx0⟩).1; rw [norm_zero] at this; linarith
  obtain ⟨n₀, hn₀⟩ := hzero
  have hle_id : ∀ n : ℕ, n₀ ≤ n → ψ n ≤ n := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => rw [hn₀]; omega
    | succ j _ ih => exact (zChain_succ_step_le k hQ hψ j).trans (by omega)
  have hγ_ge1 : 1 ≤ Qhat.natDegree := by rw [hQhat_deg]; exact Nat.pos_of_ne_zero hQdeg
  obtain ⟨R, hR1, hlow⟩ := poly_norm_eval_lower_bound Qhat hγ_ge1
  have hc_pos : 0 < ‖Qhat.leadingCoeff‖ := norm_pos_iff.mpr
    (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt (n := 0) hγ_ge1))
  have hpow := (tendsto_nat_rpow_two_zpow_atTop m).comp
    (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩ :
      Filter.Tendsto (fun n : ℕ ↦ 2 * n + 1) Filter.atTop Filter.atTop)
  obtain ⟨N, hN⟩ := (hpow.eventually_gt_atTop (max R (2 / ‖Qhat.leadingCoeff‖ + 1))).exists
  let n : ℕ := max n₀ N
  let y : ℝ := ((2 * n + 1 : ℕ) : ℝ) ^ ((2 : ℝ) ^ m)
  have hyn : max R (2 / ‖Qhat.leadingCoeff‖ + 1) < y :=
    hN.trans_le (nat_rpow_mono m (by omega : 2 * N + 1 ≤ 2 * n + 1))
  have hy1 : 1 < y := lt_of_le_of_lt (hR1.trans (le_max_left _ _)) hyn
  have hy_sq_eq : ((2 * n + 1 : ℕ) : ℝ) ^ ((2 : ℝ) ^ (m + 1)) = y ^ 2 := by
    have h2m : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ m * 2 := by rw [zpow_add₀ two_ne_zero, zpow_one]
    rw [h2m, Real.rpow_mul (by positivity)]; norm_cast
  have hx_mem : ((y ^ 2 : ℝ) : ℂ) ∈ complexAnnulus (2 * n) (m + 1) := by
    rw [mem_complexAnnulus_iff, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg y), ← hy_sq_eq]
    exact ⟨nat_rpow_mono (m + 1) (by omega), le_rfl⟩
  have hψn : ψ n ≤ n := hle_id n (le_max_left n₀ N)
  have hup : ‖Qhat.eval ((y ^ 2 : ℝ) : ℂ)‖ ≤ y :=
    (hψ n ⟨_, hx_mem, rfl⟩).2.trans (nat_rpow_mono m (by omega : 2 * ψ n + 1 ≤ 2 * n + 1))
  have hz_norm : ‖((y ^ 2 : ℝ) : ℂ)‖ = y ^ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg y)]
  have hlow_n := hlow ((y ^ 2 : ℝ) : ℂ)
    (by rw [hz_norm]; exact ((le_max_left _ _).trans hyn.le).trans (by nlinarith))
  rw [hz_norm] at hlow_n
  have hpow_ge : (y ^ 2) ^ 1 ≤ (y ^ 2) ^ Qhat.natDegree := pow_le_pow_right₀ (by nlinarith) hγ_ge1
  have hcy : 1 < (‖Qhat.leadingCoeff‖ / 2) * y := by
    have h1 : 2 / ‖Qhat.leadingCoeff‖ < y := by
      linarith [(le_max_right R (2 / ‖Qhat.leadingCoeff‖ + 1)).trans_lt hyn]
    have h2 : 2 < y * ‖Qhat.leadingCoeff‖ := (div_lt_iff₀ hc_pos).mp h1; linarith
  have hmul_gt : y < (‖Qhat.leadingCoeff‖ / 2) * (y ^ 2) ^ Qhat.natDegree := calc
    y = 1 * y := (one_mul y).symm
    _ < ((‖Qhat.leadingCoeff‖ / 2) * y) * y := mul_lt_mul_of_pos_right hcy (by positivity)
    _ = (‖Qhat.leadingCoeff‖ / 2) * (y ^ 2) ^ 1 := by ring
    _ ≤ (‖Qhat.leadingCoeff‖ / 2) * (y ^ 2) ^ Qhat.natDegree :=
      mul_le_mul_of_nonneg_left hpow_ge (by positivity)
  linarith

private lemma polyReducible_zChainSet_of_le (k : Subfield ℂ) {m n : ℤ} (hmn : m ≤ n) :
    PolyReducible (zChainSet k m) (zChainSet k n) := by
  obtain ⟨d, rfl⟩ := Int.exists_add_of_le hmn
  induction d with
  | zero => simpa using PolyReducible.refl (zChainSet k m)
  | succ d ih =>
    exact (ih (by omega)).trans ⟨Polynomial.X ^ 2,
      by simpa [add_assoc] using zChainSet_preimage_sq k (m + (d : ℤ))⟩

/-- Order embedding `ℤ ↪o PolyClass k` sending `m` to `[zChainSet k m]`. -/
noncomputable def zChainOrderEmbedding (k : Subfield ℂ) [IsAlgClosed k] : ℤ ↪o PolyClass k :=
  OrderEmbedding.ofStrictMono (fun m ↦ PolyClass.mk (zChainSet k m)) fun m n hmn ↦ by
    rw [PolyClass.lt_iff, polyStrictReducible_iff]
    exact ⟨polyReducible_zChainSet_of_le k hmn.le, fun h ↦ not_polyReducible_zChainSet_succ k m
      ((polyReducible_zChainSet_of_le k (by omega : m + 1 ≤ n)).trans h.2)⟩

@[simp, grind =]
lemma zChainOrderEmbedding_apply (k : Subfield ℂ) [IsAlgClosed k] (m : ℤ) :
    zChainOrderEmbedding k m = PolyClass.mk (zChainSet k m) := rfl

/-- Proposition `\label{longzchain}`: for any algebraically closed subfield `k` of `ℂ`, there
exists a `≤_p`-chain of order type `ℤ` all of whose representatives are unbounded and
co-unbounded in `ℂ`. -/
theorem exists_zChain_unbounded_counbounded (k : Subfield ℂ) [IsAlgClosed k] :
    ∃ f : ℤ ↪o PolyClass k, ∀ m : ℤ, ∀ A : Set k, PolyClass.mk A = f m →
      ¬ Bornology.IsBounded ((↑) '' A : Set ℂ) ∧
      ¬ Bornology.IsBounded ((↑) '' Aᶜ : Set ℂ) := by
  refine ⟨zChainOrderEmbedding k, fun m A hA ↦ ?_⟩
  rw [zChainOrderEmbedding_apply, PolyClass.eq_iff] at hA
  have hAne : A ≠ ∅ := fun h ↦ by
    have hZ : zChainSet k m = ∅ := eq_empty_of_polyReducible_empty (h ▸ hA.2)
    exact zChainSet_unbounded k m (by rw [hZ]; simp)
  have hAuniv : A ≠ Set.univ := fun h ↦ by
    have hZ : zChainSet k m = Set.univ := eq_univ_of_polyReducible_univ (h ▸ hA.2)
    exact zChainSet_compl_unbounded k m (by rw [hZ, compl_univ]; simp)
  have hZne : zChainSet k m ≠ ∅ := fun h ↦ zChainSet_unbounded k m (by rw [h]; simp)
  have hZuniv : zChainSet k m ≠ Set.univ := fun h ↦
    zChainSet_compl_unbounded k m (by rw [h, compl_univ]; simp)
  exact ⟨fun h ↦ zChainSet_unbounded k m
      ((isBounded_image_coe_iff_of_comparable k hAne hAuniv hZne hZuniv (Or.inl hA.1)).mp h),
    fun h ↦ zChainSet_compl_unbounded k m
      ((isBounded_compl_image_coe_iff_of_comparable k hAne hAuniv hZne hZuniv (Or.inl hA.1)).mp h)⟩

/-- The set $A = \bigcup_{m \in \mathbb{Z}} \mathcal{C}_2^{2m} \cap k$ from Remark
`\label{060520221239}`. -/
def evenParityAnnulusSet (k : Subfield ℂ) : Set k :=
  ((↑) : k → ℂ) ⁻¹' ⋃ m : ℤ, complexAnnulus 2 (2 * m)

lemma evenParityAnnulusSet_def (k : Subfield ℂ) :
    evenParityAnnulusSet k = ((↑) : k → ℂ) ⁻¹' ⋃ m : ℤ, complexAnnulus 2 (2 * m) := rfl

@[simp, grind =]
lemma mem_evenParityAnnulusSet_iff {k : Subfield ℂ} {x : k} :
    x ∈ evenParityAnnulusSet k ↔ ∃ m : ℤ, (x : ℂ) ∈ complexAnnulus 2 (2 * m) := by
  simp [evenParityAnnulusSet_def]

/-- The set $B = \bigcup_{m \in \mathbb{Z}} \mathcal{C}_2^{2m+1} \cap k$ from Remark
`\label{060520221239}`. -/
def oddParityAnnulusSet (k : Subfield ℂ) : Set k :=
  ((↑) : k → ℂ) ⁻¹' ⋃ m : ℤ, complexAnnulus 2 (2 * m + 1)

lemma oddParityAnnulusSet_def (k : Subfield ℂ) :
    oddParityAnnulusSet k = ((↑) : k → ℂ) ⁻¹' ⋃ m : ℤ, complexAnnulus 2 (2 * m + 1) := rfl

@[simp, grind =]
lemma mem_oddParityAnnulusSet_iff {k : Subfield ℂ} {x : k} :
    x ∈ oddParityAnnulusSet k ↔ ∃ m : ℤ, (x : ℂ) ∈ complexAnnulus 2 (2 * m + 1) := by
  simp [oddParityAnnulusSet_def]

private lemma complexAnnulus_two_lt {r₁ r₂ : ℤ} (h : r₁ < r₂) :
    (3 : ℝ) ^ ((2 : ℝ) ^ r₁) < (2 : ℝ) ^ ((2 : ℝ) ^ r₂) := by
  have hr_le : (2 : ℝ) ^ r₁ * 2 ≤ (2 : ℝ) ^ r₂ := by
    rw [show (2 : ℝ) ^ r₁ * 2 = (2 : ℝ) ^ (r₁ + 1) by rw [zpow_add₀ two_ne_zero, zpow_one]]
    exact zpow_le_zpow_right₀ one_le_two (by omega)
  have h4_le : (4 : ℝ) ^ ((2 : ℝ) ^ r₁) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ r₂) := calc
    (4 : ℝ) ^ ((2 : ℝ) ^ r₁) = ((2 : ℝ) ^ (2 : ℝ)) ^ ((2 : ℝ) ^ r₁) := by norm_num
    _ = (2 : ℝ) ^ (2 * (2 : ℝ) ^ r₁) := (Real.rpow_mul zero_le_two _ _).symm
    _ ≤ (2 : ℝ) ^ ((2 : ℝ) ^ r₂) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  exact (Real.rpow_lt_rpow (by norm_num) (by norm_num) (rpow_two_zpow_pos r₁)).trans_le h4_le

private lemma complexAnnulus_two_disjoint {r₁ r₂ : ℤ} (h : r₁ < r₂) :
    Disjoint (complexAnnulus 2 r₁) (complexAnnulus 2 r₂) :=
  Set.disjoint_iff.mpr fun x ⟨hx₁, hx₂⟩ ↦ by
    have h1 : ‖x‖ ≤ (3 : ℝ) ^ ((2 : ℝ) ^ r₁) := by simpa [mem_complexAnnulus_iff] using hx₁.2
    have h2 : (2 : ℝ) ^ ((2 : ℝ) ^ r₂) ≤ ‖x‖ := by simpa [mem_complexAnnulus_iff] using hx₂.1
    linarith [complexAnnulus_two_lt h]

/-- `evenParityAnnulusSet k` and `oddParityAnnulusSet k` are polynomially bireducible (witnessed by
$X^2$). -/
theorem polyBireducible_evenParity_oddParity (k : Subfield ℂ) :
    PolyBireducible (evenParityAnnulusSet k) (oddParityAnnulusSet k) := by
  refine ⟨⟨Polynomial.X ^ 2, ?_⟩, ⟨Polynomial.X ^ 2, ?_⟩⟩
  · ext x; simp only [mem_evenParityAnnulusSet_iff, Set.mem_preimage, Polynomial.eval_pow,
      Polynomial.eval_X, SubmonoidClass.coe_pow, mem_oddParityAnnulusSet_iff]
    exact exists_congr fun m ↦ mem_complexAnnulus_sq_iff 2 (2 * m) (x : ℂ)
  · ext x; simp only [mem_oddParityAnnulusSet_iff, Set.mem_preimage, Polynomial.eval_pow,
      Polynomial.eval_X, SubmonoidClass.coe_pow, mem_evenParityAnnulusSet_iff]
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨m + 1, by simpa [show 2 * (m + 1) = (2 * m + 1) + 1 by ring] using
        (mem_complexAnnulus_sq_iff 2 (2 * m + 1) (x : ℂ)).mp hm⟩,
      fun ⟨m, hm⟩ ↦ ⟨m - 1, (mem_complexAnnulus_sq_iff 2 (2 * (m - 1) + 1) (x : ℂ)).mpr
        (by simpa [show 2 * (m - 1) + 1 + 1 = 2 * m by ring] using hm)⟩⟩

private lemma tendsto_two_rpow_two_zpow (d : ℤ) :
    Filter.Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ ((2 : ℝ) ^ (2 * (m : ℤ) + d)))
      Filter.atTop Filter.atTop := by
  have ht1 : Filter.Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (2 * (m : ℤ) + d))
      Filter.atTop Filter.atTop := by
    have heq : (fun m : ℕ ↦ (2 : ℝ) ^ (2 * (m : ℤ) + d)) =
        fun m : ℕ ↦ (2 : ℝ) ^ (2 * m : ℕ) * (2 : ℝ) ^ d := by
      ext m; rw [zpow_add₀ two_ne_zero]; norm_cast
    rw [heq]; exact ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
      (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)).atTop_mul_const
      (rpow_two_zpow_pos d)
  exact (tendsto_rpow_atTop_of_base_gt_one 2 one_lt_two).comp ht1

private lemma parityAnnulusSet_infinite (k : Subfield ℂ) [IsAlgClosed k] (d : ℤ) :
    (((↑) : k → ℂ) ⁻¹' ⋃ m : ℤ, complexAnnulus 2 (2 * m + d)).Infinite := fun hfin ↦
  unbounded_of_forall_gt (fun R ↦ by
    obtain ⟨m, hm⟩ := ((tendsto_two_rpow_two_zpow d).eventually_gt_atTop (max R 0)).exists
    obtain ⟨x, hx1, hx2⟩ := exists_mem_k_in_open_annulus k (by positivity)
      (nat_rpow_strictMono (2 * (m : ℤ) + d) (by omega : 2 < 3))
    exact ⟨x, Set.mem_iUnion.mpr ⟨m, by simpa using ⟨hx1.le, hx2.le⟩⟩,
      lt_of_le_of_lt (le_max_left R 0) (hm.trans (by simpa using hx1))⟩) ((hfin.image _).isBounded)

private lemma isClosed_union_annulus_two_or_ball (p : ℤ → ℤ) (hp : StrictMono p) :
    IsClosed ((⋃ m : ℤ, complexAnnulus 2 (p m)) ∪ {z : ℂ | ‖z‖ ≤ 1}) := by
  have hsub_le : ∀ n : ℕ, p (-(n : ℤ)) ≤ p 0 - n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => have := hp (by omega : -((n + 1 : ℕ) : ℤ) < -(n : ℤ)); omega
  have hadd_ge : ∀ n : ℕ, p 0 + n ≤ p n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => have := hp (by omega : (n : ℤ) < ((n + 1 : ℕ) : ℤ)); omega
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]; intro z hz
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or,
    not_exists, not_le] at hz
  have h1 : 1 < ‖z‖ := hz.2
  have hlo : ∃ M₁ : ℤ, ∀ m : ℤ, m < M₁ → (3 : ℝ) ^ ((2 : ℝ) ^ p m) < (1 + ‖z‖) / 2 := by
    have ht_zero : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℤ))) Filter.atTop (nhds 0) := by
      have : (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℤ))) = fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n := by
        ext n; rw [zpow_neg, zpow_natCast, inv_pow]
      rw [this]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have ht_rpow : Filter.Tendsto (fun x : ℝ ↦ (3 : ℝ) ^ x) (nhds 0) (nhds 1) := by
      simpa [Real.rpow_zero] using
        (Real.continuousAt_const_rpow (a := (3 : ℝ)) (b := 0) (by positivity)).tendsto
    obtain ⟨N, hN⟩ := ((ht_rpow.comp ht_zero).eventually
      (Iio_mem_nhds (by linarith : (1 : ℝ) < (1 + ‖z‖) / 2))).exists_forall_of_atTop
    refine ⟨-((p 0 + N).toNat + 1 : ℤ), fun m hm ↦ ?_⟩
    have hm_le : p m ≤ -(N : ℤ) := by
      have hneg : m = -((-m).toNat : ℤ) := by omega
      have hle := hsub_le (-m).toNat; rw [← hneg] at hle; omega
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
      (zpow_le_zpow_right₀ one_le_two hm_le)).trans_lt (hN N le_rfl)
  have hhi : ∃ M₂ : ℤ, ∀ m : ℤ, M₂ < m → ‖z‖ + 1 < (2 : ℝ) ^ ((2 : ℝ) ^ p m) := by
    have ht1 : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (p 0 + (n : ℤ)))
        Filter.atTop Filter.atTop := by
      have heq : (fun n : ℕ ↦ (2 : ℝ) ^ (p 0 + (n : ℤ))) =
          fun n : ℕ ↦ (2 : ℝ) ^ p 0 * (2 : ℝ) ^ n := by
        ext n; rw [zpow_add₀ two_ne_zero]; norm_cast
      rw [heq]
      exact (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop (rpow_two_zpow_pos (p 0))
    obtain ⟨N, hN⟩ := (((tendsto_rpow_atTop_of_base_gt_one 2 one_lt_two).comp
      ht1).eventually_gt_atTop (‖z‖ + 1)).exists
    refine ⟨(N : ℤ), fun m hm ↦ ?_⟩
    have hge : p 0 + N ≤ p m := (hadd_ge N).trans (hp.monotone (by omega))
    exact hN.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (zpow_le_zpow_right₀ one_le_two hge))
  obtain ⟨M₁, hM₁⟩ := hlo; obtain ⟨M₂, hM₂⟩ := hhi
  refine ⟨{w : ℂ | (1 + ‖z‖) / 2 < ‖w‖ ∧ ‖w‖ < ‖z‖ + 1} ∩
    (⋃ m ∈ Finset.Icc M₁ M₂, complexAnnulus 2 (p m))ᶜ, ?_, ?_, ?_⟩
  · rintro w ⟨⟨hw1, hw2⟩, hw_not⟩ hmem; rcases hmem with hmem1 | hw_le
    · rcases Set.mem_iUnion.mp hmem1 with ⟨m, hm⟩
      rcases lt_or_ge m M₁ with hlt | hge
      · have h3 : ‖w‖ ≤ (3 : ℝ) ^ ((2 : ℝ) ^ p m) := by simpa [mem_complexAnnulus_iff] using hm.2
        linarith [hM₁ m hlt]
      · rcases le_or_gt m M₂ with hle | hgt
        · exact hw_not (Set.mem_iUnion₂.mpr ⟨m, Finset.mem_Icc.mpr ⟨hge, hle⟩, hm⟩)
        · have h2 : (2 : ℝ) ^ ((2 : ℝ) ^ p m) ≤ ‖w‖ := by simpa [mem_complexAnnulus_iff] using hm.1
          linarith [hM₂ m hgt]
    · have : ‖w‖ ≤ 1 := hw_le; linarith
  · refine IsOpen.inter ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)) ?_
    rw [isOpen_compl_iff]; exact (Finset.finite_toSet _).isClosed_biUnion fun _ _ ↦
      (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
  · refine ⟨⟨by linarith, by linarith⟩, fun hz_in ↦ ?_⟩
    rcases Set.mem_iUnion₂.mp hz_in with ⟨m, _, hm⟩; exact hz.1 m hm

private lemma linearPoly_image_annulus_subset (k : Subfield ℂ) [IsAlgClosed k]
    (L : LinearPoly k) (p q : ℤ → ℤ) (hq : StrictMono q)
    (hpre : (((↑) : k → ℂ) ⁻¹' ⋃ m : ℤ, complexAnnulus 2 (p m)) =
      L.eval ⁻¹' (((↑) : k → ℂ) ⁻¹' ⋃ n : ℤ, complexAnnulus 2 (q n)))
    {m : ℤ} (hm_gt : 1 < ‖(L.coeff : ℂ)‖ * (2 : ℝ) ^ ((2 : ℝ) ^ p m) - ‖(L.const : ℂ)‖) :
    ∃ n : ℤ, (fun z : ℂ ↦ (L.coeff : ℂ) * z + (L.const : ℂ)) '' complexAnnulus 2 (p m) ⊆
      complexAnnulus 2 (q n) := by
  let Lhat : ℂ → ℂ := fun z ↦ (L.coeff : ℂ) * z + (L.const : ℂ)
  have hLcont : Continuous Lhat := (continuous_const.mul continuous_id).add continuous_const
  let Vcl : Set ℂ := (⋃ n : ℤ, complexAnnulus 2 (q n)) ∪ {w : ℂ | ‖w‖ ≤ 1}
  have hVcl : IsClosed Vcl := isClosed_union_annulus_two_or_ball q hq
  have hrlt := nat_rpow_strictMono (p m) (by omega : 2 < 3)
  have hsub_cl : Lhat '' complexAnnulus 2 (p m) ⊆ Vcl := by
    have hsub_int : Lhat '' {z : ℂ | (2 : ℝ) ^ ((2 : ℝ) ^ p m) < ‖z‖ ∧
        ‖z‖ < ((3 : ℕ) : ℝ) ^ ((2 : ℝ) ^ p m)} ⊆ Vcl := by
      rintro _ ⟨z, hz, rfl⟩; by_contra hz_not
      let W : Set ℂ := {w : ℂ | (2 : ℝ) ^ ((2 : ℝ) ^ p m) < ‖w‖ ∧
        ‖w‖ < ((3 : ℕ) : ℝ) ^ ((2 : ℝ) ^ p m)} ∩ Lhat ⁻¹' Vclᶜ
      have hWo : IsOpen W := ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)).inter (hVcl.isOpen_compl.preimage hLcont)
      obtain ⟨w, hwW, hwk⟩ := (dense_subfield_complex k).inter_open_nonempty W hWo ⟨z, hz, hz_not⟩
      have hwA : (⟨w, hwk⟩ : k) ∈ ((↑) : k → ℂ) ⁻¹' ⋃ r : ℤ, complexAnnulus 2 (p r) :=
        Set.mem_iUnion.mpr ⟨m, hwW.1.1.le, hwW.1.2.le⟩
      rw [hpre, Set.mem_preimage, Set.mem_preimage] at hwA
      have hL_eq : ((L.eval ⟨w, hwk⟩ : k) : ℂ) = Lhat w := by simp [LinearPoly.eval_def, Lhat]
      rw [hL_eq] at hwA; exact hwW.2 (Or.inl hwA)
    have hcl_sub : complexAnnulus 2 (p m) ⊆ Lhat ⁻¹' Vcl :=
      (dense_interior_annulus (by positivity) (by simpa using hrlt)).trans
        (closure_minimal (fun z hz ↦ hsub_int ⟨z, hz, rfl⟩) (hVcl.preimage hLcont))
    rintro _ ⟨z, hz, rfl⟩; exact hcl_sub hz
  have hnorm_gt : ∀ z ∈ complexAnnulus 2 (p m), 1 < ‖Lhat z‖ := fun z hz ↦ by
    have htri : ‖(L.coeff : ℂ) * z‖ ≤ ‖Lhat z‖ + ‖(L.const : ℂ)‖ := calc
      ‖(L.coeff : ℂ) * z‖ = ‖Lhat z - (L.const : ℂ)‖ := by dsimp only [Lhat]; ring_nf
      _ ≤ ‖Lhat z‖ + ‖(L.const : ℂ)‖ := norm_sub_le _ _
    rw [norm_mul] at htri
    have hmul := mul_le_mul_of_nonneg_left (by simpa using hz.1) (norm_nonneg (L.coeff : ℂ))
    linarith
  have hsub_u : Lhat '' complexAnnulus 2 (p m) ⊆ ⋃ n : ℤ, complexAnnulus 2 (q n) := fun _ hw ↦
    (hsub_cl hw).elim id fun hw_le ↦ by
      rcases hw with ⟨z, hz, rfl⟩; exact absurd (hnorm_gt z hz) (not_lt_of_ge hw_le)
  have hconn : IsConnected (Lhat '' complexAnnulus 2 (p m)) :=
    (isConnected_annulus (by positivity) (by simpa using hrlt.le)).image Lhat hLcont.continuousOn
  obtain ⟨z₀, hz₀⟩ := hconn.nonempty
  rcases Set.mem_iUnion.mp (hsub_u hz₀) with ⟨n, hn⟩
  refine ⟨n, isConnected_subset_annulus_of_cut hconn hsub_u (i := n)
    (lo := ((3 : ℝ) ^ ((2 : ℝ) ^ q (n - 1)) + (2 : ℝ) ^ ((2 : ℝ) ^ q n)) / 2)
    (hi := ((3 : ℝ) ^ ((2 : ℝ) ^ q n) + (2 : ℝ) ^ ((2 : ℝ) ^ q (n + 1))) / 2)
    ?_ ?_ ?_ ⟨z₀, hz₀, hn⟩⟩
  · have := complexAnnulus_two_lt (hq (by omega : n - 1 < n)); norm_num at this ⊢; linarith
  · have := complexAnnulus_two_lt (hq (by omega : n < n + 1)); norm_num at this ⊢; linarith
  · intro j hjn; rcases lt_or_gt_of_ne hjn with hlt | hgt
    · left
      have h1 : (3 : ℝ) ^ ((2 : ℝ) ^ q j) ≤ (3 : ℝ) ^ ((2 : ℝ) ^ q (n - 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (zpow_le_zpow_right₀ one_le_two (hq.monotone (by omega : j ≤ n - 1)))
      have h2 := complexAnnulus_two_lt (hq (by omega : n - 1 < n))
      have h3 : ((2 + 1 : ℕ) : ℝ) = 3 := by norm_num
      rw [h3]; linarith
    · right
      have h1 : (2 : ℝ) ^ ((2 : ℝ) ^ q (n + 1)) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ q j) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (zpow_le_zpow_right₀ one_le_two (hq.monotone (by omega : n + 1 ≤ j)))
      have h2 := complexAnnulus_two_lt (hq (by omega : n < n + 1))
      have h3 : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [h3]; linarith

private lemma exists_unit_align_complex (c c' : ℂ) (hc : c ≠ 0) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ (∀ r : ℝ, 0 ≤ r → ‖c * ((r : ℂ) * u) + c'‖ = ‖c‖ * r + ‖c'‖) ∧
      (∀ r : ℝ, ‖c'‖ ≤ ‖c‖ * r → ‖c * (-(r : ℂ) * u) + c'‖ = ‖c‖ * r - ‖c'‖) := by
  by_cases hc'0 : c' = 0
  · refine ⟨1, by simp, fun r hr ↦ by simp [hc'0, Complex.norm_real, Real.norm_of_nonneg hr],
      fun r hr ↦ ?_⟩
    have hr0 : 0 ≤ r := by
      have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc; rw [hc'0, norm_zero] at hr; nlinarith
    simp [hc'0, Complex.norm_real, Real.norm_of_nonneg hr0]
  · have hnc : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
    have hnc' : ‖c'‖ ≠ 0 := norm_ne_zero_iff.mpr hc'0
    have hcℂ : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnc
    have hc'ℂ : (‖c'‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnc'
    refine ⟨(c' / (‖c'‖ : ℂ)) / (c / (‖c‖ : ℂ)), ?_, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · simp [Complex.norm_real, hnc, hnc']
    · have hEq : c * ((r : ℂ) * ((c' / (‖c'‖ : ℂ)) / (c / (‖c‖ : ℂ)))) + c' =
          (((‖c‖ * r + ‖c'‖) / ‖c'‖ : ℝ) : ℂ) * c' := by push_cast; field_simp
      rw [hEq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hnc']
    · have hEq : c * (-(r : ℂ) * ((c' / (‖c'‖ : ℂ)) / (c / (‖c‖ : ℂ)))) + c' =
          (((-(‖c‖ * r - ‖c'‖)) / ‖c'‖ : ℝ) : ℂ) * c' := by push_cast; field_simp; ring
      rw [hEq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg,
        abs_of_nonneg (by linarith), abs_of_nonneg (norm_nonneg _), div_mul_cancel₀ _ hnc']

private lemma linearPoly_complex_inv_eq {k : Subfield ℂ} (L : LinearPoly k) (z : ℂ) :
    (L⁻¹.coeff : ℂ) * ((L.coeff : ℂ) * z + (L.const : ℂ)) + (L⁻¹.const : ℂ) = z ∧
    (L.coeff : ℂ) * ((L⁻¹.coeff : ℂ) * z + (L⁻¹.const : ℂ)) + (L.const : ℂ) = z := by
  have hc0 : (L.coeff : ℂ) ≠ 0 := Subtype.coe_injective.ne L.coeff_ne_zero
  have h1 : (L⁻¹.coeff : ℂ) = (L.coeff : ℂ)⁻¹ := by simp [LinearPoly.coeff_inv]
  have h2 : (L⁻¹.const : ℂ) = -((L.coeff : ℂ)⁻¹ * (L.const : ℂ)) := by simp [LinearPoly.const_inv]
  rw [h1, h2]; constructor <;> field_simp [hc0] <;> ring

private lemma annulus_ratio_contradiction {c c' : ℂ} {m : ℕ} {n : ℤ} (hc0 : c ≠ 0) (hm1 : 1 ≤ m)
    (hc'_lt : 3 * ‖c'‖ < ‖c‖ * (2 : ℝ) ^ ((2 : ℝ) ^ (2 * (m : ℤ))))
    (hn : (fun z : ℂ ↦ c * z + c') '' complexAnnulus 2 (2 * (m : ℤ)) ⊆
      complexAnnulus 2 (2 * n + 1))
    (hinv : ∀ y ∈ complexAnnulus 2 (2 * n + 1),
      ∃ x ∈ complexAnnulus 2 (2 * (m : ℤ)), c * x + c' = y) : False := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  let r₁ : ℝ := (2 : ℝ) ^ ((2 : ℝ) ^ (2 * (m : ℤ)))
  let r₂ : ℝ := (3 : ℝ) ^ ((2 : ℝ) ^ (2 * (m : ℤ)))
  let s₁ : ℝ := (2 : ℝ) ^ ((2 : ℝ) ^ (2 * n + 1))
  let s₂ : ℝ := (3 : ℝ) ^ ((2 : ℝ) ^ (2 * n + 1))
  have hr₁_le_r₂ : r₁ ≤ r₂ := by
    simpa [r₁, r₂] using (nat_rpow_strictMono (2 * (m : ℤ)) (by omega : 2 < 3)).le
  obtain ⟨u, hu_norm, halign, hantialign⟩ := exists_unit_align_complex c c' hc0
  have hs₂_ge : ‖c‖ * r₂ + ‖c'‖ ≤ s₂ := by
    have hx_mem : (r₂ : ℂ) * u ∈ complexAnnulus 2 (2 * (m : ℤ)) := by
      rw [mem_complexAnnulus_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        hu_norm, mul_one]; exact ⟨hr₁_le_r₂, le_rfl⟩
    have h : ‖c * ((r₂ : ℂ) * u) + c'‖ ≤ s₂ := by
      simpa [s₂, mem_complexAnnulus_iff] using (hn ⟨_, hx_mem, rfl⟩).2
    linarith [halign r₂ (by positivity)]
  have hs₂_le : s₂ ≤ ‖c‖ * r₂ + ‖c'‖ := by
    have hy_mem : (s₂ : ℂ) ∈ complexAnnulus 2 (2 * n + 1) := by
      rw [mem_complexAnnulus_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact ⟨by simpa [s₂] using (nat_rpow_strictMono (2 * n + 1) (by omega : 2 < 3)).le,
        by dsimp [s₂]; norm_num⟩
    obtain ⟨x, hx, hcx⟩ := hinv (s₂ : ℂ) hy_mem
    have hs2_eq : s₂ = ‖c * x + c'‖ := by
      rw [hcx, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hx2 : ‖x‖ ≤ r₂ := by simpa [mem_complexAnnulus_iff, r₂] using hx.2
    have hnorm_le : ‖c * x + c'‖ ≤ ‖c‖ * r₂ + ‖c'‖ := (norm_add_le _ _).trans
      (by rw [norm_mul]; exact add_le_add_left (mul_le_mul_of_nonneg_left hx2 hc_pos.le) _)
    linarith
  have hs₁_le : s₁ ≤ ‖c‖ * r₁ - ‖c'‖ := by
    have hx_mem : -(r₁ : ℂ) * u ∈ complexAnnulus 2 (2 * (m : ℤ)) := by
      rw [mem_complexAnnulus_iff, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), hu_norm, mul_one]; exact ⟨le_rfl, hr₁_le_r₂⟩
    have h := (hn ⟨_, hx_mem, rfl⟩).1
    have h2 : ((2 : ℕ) : ℝ) ^ ((2 : ℝ) ^ (2 * n + 1)) = s₁ := by dsimp [s₁]
    rw [h2] at h; linarith [hantialign r₁ (by linarith [norm_nonneg c'])]
  have hs₁_ge : ‖c‖ * r₁ - ‖c'‖ ≤ s₁ := by
    have hy_mem : (s₁ : ℂ) ∈ complexAnnulus 2 (2 * n + 1) := by
      rw [mem_complexAnnulus_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact ⟨by dsimp [s₁]; norm_num,
        by simpa [s₁] using (nat_rpow_strictMono (2 * n + 1) (by omega : 2 < 3)).le⟩
    obtain ⟨x, hx, hcx⟩ := hinv (s₁ : ℂ) hy_mem
    have hs1_eq : s₁ = ‖c * x + c'‖ := by
      rw [hcx, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hsub := norm_sub_le (c * x + c') c'; rw [add_sub_cancel_right, norm_mul] at hsub
    have hmul := mul_le_mul_of_nonneg_left (by simpa [r₁] using hx.1) hc_pos.le
    linarith
  have hs₂_eq : s₂ = ‖c‖ * r₂ + ‖c'‖ := le_antisymm hs₂_le hs₂_ge
  have hs₁_eq : s₁ = ‖c‖ * r₁ - ‖c'‖ := le_antisymm hs₁_le hs₁_ge
  have hden_pos : 0 < ‖c‖ * r₁ - ‖c'‖ := by linarith [norm_nonneg c']
  let Q : ℝ := (3 / 2 : ℝ) ^ ((2 : ℝ) ^ (2 * (m : ℤ)))
  have hQ_eq : r₂ / r₁ = Q := by
    dsimp only [r₁, r₂, Q]; rw [← Real.div_rpow (by positivity) (by positivity)]
  have hratio_s : s₂ / s₁ = (3 / 2 : ℝ) ^ ((2 : ℝ) ^ (2 * n + 1)) := by
    dsimp only [s₁, s₂]; rw [← Real.div_rpow (by positivity) (by positivity)]
  have hQ_gt4 : 4 < Q := by
    have hexp : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * (m : ℤ)) := by
      have h1 : (2 : ℝ) ^ (2 : ℤ) ≤ (2 : ℝ) ^ (2 * (m : ℤ)) :=
        zpow_le_zpow_right₀ one_le_two (by omega)
      norm_num at h1; exact h1
    exact (by norm_num : (4 : ℝ) < (3 / 2 : ℝ) ^ (4 : ℝ)).trans_le
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
  have hQ_le : Q ≤ s₂ / s₁ := by
    rw [← hQ_eq, hs₂_eq, hs₁_eq, div_le_div_iff₀ (by positivity) hden_pos]
    have hnonneg : 0 ≤ ‖c'‖ * (r₁ + r₂) := by positivity
    nlinarith
  have hQ_lt_sq : s₂ / s₁ < Q ^ 2 := by
    rw [hs₂_eq, hs₁_eq]
    have hnum : ‖c‖ * r₂ + ‖c'‖ < (4 / 3) * (‖c‖ * r₂) := by
      have : (1 / 3) * (‖c‖ * r₁) ≤ (1 / 3) * (‖c‖ * r₂) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr₁_le_r₂ hc_pos.le) (by norm_num)
      linarith
    have hden : (2 / 3) * (‖c‖ * r₁) < ‖c‖ * r₁ - ‖c'‖ := by linarith
    have hlt1 : (‖c‖ * r₂ + ‖c'‖) / (‖c‖ * r₁ - ‖c'‖) <
        ((4 / 3) * (‖c‖ * r₂)) / ((2 / 3) * (‖c‖ * r₁)) := by
      rw [div_lt_div_iff₀ hden_pos (by positivity)]
      have hm1' := mul_lt_mul_of_pos_right hnum (show 0 < (2 / 3) * (‖c‖ * r₁) by positivity)
      have hm2' := mul_lt_mul_of_pos_left hden (show 0 < (4 / 3) * (‖c‖ * r₂) by positivity)
      linarith
    have h2Q : ((4 / 3) * (‖c‖ * r₂)) / ((2 / 3) * (‖c‖ * r₁)) = 2 * Q := by
      rw [← hQ_eq]; field_simp [hc_pos.ne', (show r₁ ≠ 0 by positivity)]; ring
    have h4Q : 2 * Q < Q ^ 2 := by nlinarith
    linarith
  rw [hratio_s] at hQ_le hQ_lt_sq
  have hQ_sq : Q ^ 2 = (3 / 2 : ℝ) ^ ((2 : ℝ) ^ (2 * (m : ℤ) + 1)) := by
    dsimp only [Q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (2 : ℝ) ^ (2 * (m : ℤ) + 1) = (2 : ℝ) ^ (2 * (m : ℤ)) * (2 : ℕ) by
        rw [zpow_add₀ two_ne_zero, zpow_one]; norm_cast]
  rw [hQ_sq] at hQ_lt_sq
  have hm_le_n : 2 * (m : ℤ) ≤ 2 * n + 1 :=
    (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
      ((Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 3 / 2)).mp hQ_le)
  have hn_lt_m : 2 * n + 1 < 2 * (m : ℤ) + 1 :=
    (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
      ((Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 3 / 2)).mp hQ_lt_sq)
  omega

/-- No linear polynomial reduces `evenParityAnnulusSet k` to `oddParityAnnulusSet k`. -/
theorem not_exists_linearPoly_evenParity_oddParity (k : Subfield ℂ) [IsAlgClosed k] :
    ¬ ∃ L : LinearPoly k, evenParityAnnulusSet k = L.eval ⁻¹' oddParityAnnulusSet k := by
  rintro ⟨L, hL⟩
  let c : ℂ := (L.coeff : ℂ); let c' : ℂ := (L.const : ℂ)
  have hc0 : c ≠ 0 := Subtype.coe_injective.ne L.coeff_ne_zero
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  have hL_inv : oddParityAnnulusSet k = L⁻¹.eval ⁻¹' evenParityAnnulusSet k :=
    (L⁻¹.preimage_eq_iff_image_eq _ _).mpr
      (by rw [← (L.preimage_eq_iff_image_eq _ _).mp hL, inv_smul_smul])
  have hc_inv_norm : ‖(L⁻¹.coeff : ℂ)‖ = ‖c‖⁻¹ := by simp [c]
  have hconst_inv_norm : ‖(L⁻¹.const : ℂ)‖ = ‖c‖⁻¹ * ‖c'‖ := by simp [c, c']
  obtain ⟨k₀, hk₀⟩ := ((tendsto_two_rpow_two_zpow 0).eventually_gt_atTop (‖c‖ + ‖c'‖ + 1)).exists
  let bound : ℝ := max ((3 * ‖c'‖ + 4) / ‖c‖ + 2)
    (((3 : ℝ) ^ ((2 : ℝ) ^ (2 * (k₀ : ℤ))) + ‖c'‖ + 1) / ‖c‖)
  obtain ⟨m_nat, hm_nat⟩ := ((tendsto_two_rpow_two_zpow 0).eventually_gt_atTop bound).exists
  let m : ℕ := max m_nat 1
  have hm_bd : bound < (2 : ℝ) ^ ((2 : ℝ) ^ (2 * (m : ℤ))) := hm_nat.trans_le
    (Real.rpow_le_rpow_of_exponent_le one_le_two (zpow_le_zpow_right₀ one_le_two
      (by omega : 2 * (m_nat : ℤ) + 0 ≤ 2 * (m : ℤ))))
  have hc'_lt : 3 * ‖c'‖ + 4 < ‖c‖ * (2 : ℝ) ^ ((2 : ℝ) ^ (2 * (m : ℤ))) := by
    have h1 : (3 * ‖c'‖ + 4) / ‖c‖ < (2 : ℝ) ^ ((2 : ℝ) ^ (2 * (m : ℤ))) := by
      have hle := le_max_left ((3 * ‖c'‖ + 4) / ‖c‖ + 2)
        (((3 : ℝ) ^ ((2 : ℝ) ^ (2 * (k₀ : ℤ))) + ‖c'‖ + 1) / ‖c‖)
      linarith
    have h2 := (div_lt_iff₀ hc_pos).mp h1; linarith
  obtain ⟨n, hn⟩ := linearPoly_image_annulus_subset k L (fun r ↦ 2 * r) (fun r ↦ 2 * r + 1)
    (fun _ _ h ↦ by dsimp only; omega) hL (m := (m : ℤ)) (by linarith [norm_nonneg c'])
  have hn_gt : 2 * (k₀ : ℤ) < 2 * n + 1 := by
    by_contra hle; push Not at hle
    let x₀ : ℂ := (((2 : ℝ) ^ ((2 : ℝ) ^ (2 * (m : ℤ))) : ℝ) : ℂ)
    have hx_mem : x₀ ∈ complexAnnulus 2 (2 * (m : ℤ)) := by
      rw [mem_complexAnnulus_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact ⟨le_rfl, (nat_rpow_strictMono (2 * (m : ℤ)) (by omega : 2 < 3)).le⟩
    have hy_ub : ‖c * x₀ + c'‖ ≤ (3 : ℝ) ^ ((2 : ℝ) ^ (2 * (k₀ : ℤ))) := by
      have h : ‖c * x₀ + c'‖ ≤ (3 : ℝ) ^ ((2 : ℝ) ^ (2 * n + 1)) := by
        simpa [mem_complexAnnulus_iff] using (hn ⟨x₀, hx_mem, rfl⟩).2
      exact h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
        (zpow_le_zpow_right₀ one_le_two hle))
    have htri : ‖c‖ * (2 : ℝ) ^ ((2 : ℝ) ^ (2 * (m : ℤ))) - ‖c'‖ ≤ ‖c * x₀ + c'‖ := by
      have hsub := norm_sub_le (c * x₀ + c') c'
      rw [add_sub_cancel_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)] at hsub
      linarith
    have h2 : (((3 : ℝ) ^ ((2 : ℝ) ^ (2 * (k₀ : ℤ))) + ‖c'‖ + 1) / ‖c‖) <
        (2 : ℝ) ^ ((2 : ℝ) ^ (2 * (m : ℤ))) := lt_of_le_of_lt (le_max_right _ _) hm_bd
    have h3 := (div_lt_iff₀ hc_pos).mp h2; linarith
  have hthr_inv : 1 < ‖(L⁻¹.coeff : ℂ)‖ * (2 : ℝ) ^ ((2 : ℝ) ^ (2 * n + 1)) -
      ‖(L⁻¹.const : ℂ)‖ := by
    have hr_le := Real.rpow_le_rpow_of_exponent_le one_le_two
      (zpow_le_zpow_right₀ one_le_two (by omega : 2 * (k₀ : ℤ) + 0 ≤ 2 * n + 1))
    rw [hc_inv_norm, hconst_inv_norm]
    have hdiv : 1 < ‖c‖⁻¹ * ((2 : ℝ) ^ ((2 : ℝ) ^ (2 * n + 1)) - ‖c'‖) := by
      rw [inv_mul_eq_div, one_lt_div hc_pos]; linarith
    linarith
  obtain ⟨m', hm'⟩ := linearPoly_image_annulus_subset k L⁻¹ (fun r ↦ 2 * r + 1) (fun r ↦ 2 * r)
    (fun _ _ h ↦ by dsimp only; omega) hL_inv (m := n) hthr_inv
  have hmm' : m' = (m : ℤ) := by
    let x₀ : ℂ := (((2 : ℝ) ^ ((2 : ℝ) ^ (2 * (m : ℤ))) : ℝ) : ℂ)
    have hx₀ : x₀ ∈ complexAnnulus 2 (2 * (m : ℤ)) := by
      rw [mem_complexAnnulus_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact ⟨le_rfl, (nat_rpow_strictMono (2 * (m : ℤ)) (by omega : 2 < 3)).le⟩
    have hx₀' : x₀ ∈ complexAnnulus 2 (2 * m') := by
      have hmem : (L⁻¹.coeff : ℂ) * ((L.coeff : ℂ) * x₀ + (L.const : ℂ)) + (L⁻¹.const : ℂ) ∈
          complexAnnulus 2 (2 * m') := hm' ⟨c * x₀ + c', hn ⟨x₀, hx₀, rfl⟩, rfl⟩
      rwa [(linearPoly_complex_inv_eq L x₀).1] at hmem
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Set.disjoint_left.mp (complexAnnulus_two_disjoint (by omega : 2 * m' < 2 * (m : ℤ)))
        hx₀' hx₀
    · exact Set.disjoint_left.mp (complexAnnulus_two_disjoint (by omega : 2 * (m : ℤ) < 2 * m'))
        hx₀ hx₀'
  subst hmm'
  exact annulus_ratio_contradiction hc0 (le_max_right m_nat 1) (by linarith) hn fun y hy ↦
    ⟨(L⁻¹.coeff : ℂ) * y + (L⁻¹.const : ℂ), hm' ⟨y, hy, rfl⟩, (linearPoly_complex_inv_eq L y).2⟩

/-- Remark `\label{060520221239}`: for any algebraically closed subfield `k` of `ℂ`, there exist
infinite and coinfinite sets `A, B : Set k` that are polynomially bireducible, yet no linear
polynomial reduces `A` to `B`. -/
theorem exists_polyBireducible_infinite_coinfinite_not_linear (k : Subfield ℂ) [IsAlgClosed k] :
    ∃ A B : Set k, A.Infinite ∧ Aᶜ.Infinite ∧ B.Infinite ∧ Bᶜ.Infinite ∧
      PolyBireducible A B ∧ ¬ ∃ L : LinearPoly k, A = L.eval ⁻¹' B := by
  have heven_inf : (evenParityAnnulusSet k).Infinite := by
    simpa [evenParityAnnulusSet_def] using parityAnnulusSet_infinite k 0
  have hodd_inf : (oddParityAnnulusSet k).Infinite := by
    simpa [oddParityAnnulusSet_def] using parityAnnulusSet_infinite k 1
  have hdisj : Disjoint (evenParityAnnulusSet k) (oddParityAnnulusSet k) :=
    Set.disjoint_iff.mpr fun x ⟨hxA, hxB⟩ ↦ by
      rcases mem_evenParityAnnulusSet_iff.mp hxA with ⟨m, hm⟩
      rcases mem_oddParityAnnulusSet_iff.mp hxB with ⟨n, hn⟩
      rcases lt_trichotomy (2 * m) (2 * n + 1) with hlt | heq | hgt
      · exact Set.disjoint_left.mp (complexAnnulus_two_disjoint hlt) hm hn
      · omega
      · exact Set.disjoint_left.mp (complexAnnulus_two_disjoint hgt) hn hm
  exact ⟨evenParityAnnulusSet k, oddParityAnnulusSet k, heven_inf,
    hodd_inf.mono hdisj.subset_compl_left, hodd_inf, heven_inf.mono hdisj.subset_compl_right,
    polyBireducible_evenParity_oddParity k, not_exists_linearPoly_evenParity_oddParity k⟩

end SubfieldsComplex

end Papers.arxiv_2301_12771
