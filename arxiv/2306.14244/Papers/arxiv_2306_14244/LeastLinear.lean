module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongying Lin, Lu Zheng, Bo Zhou, "Largest
   and Least H-Eigenvalues of Symmetric Tensors and Hypergraphs", arXiv:2306.14244,
   https://arxiv.org/abs/2306.14244. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2306_14244.LeastInterlacing

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Least Eigenvectors of Linear Uniform Hypergraphs

Formalizes Theorem 5.3 (`\label{linear}`, `\eqref{Eq-22-5-25}`) and Theorem 5.4
(`\label{linear+}`) from Hongying Lin, Lu Zheng, and Bo Zhou, *Largest and Least H-Eigenvalues
of Symmetric Tensors and Hypergraphs* (`arXiv:2306.14244v1`).

## Main declarations

- **Theorem 5.3 (`\label{linear}`, `\eqref{Eq-22-5-25}`)**:
  `leastEigenvector_coord_pow_le_of_isLinear`, `leastEigenvector_coord_pow_eq_iff_of_isLinear`.
- **Theorem 5.4 (`\label{linear+}`)**:
  `maxLeastEigenvectorCoord_le_of_isLinear`, `maxLeastEigenvectorCoord_eq_iff_of_isLinear`.

## Source correspondence

- `main.tex` lines 1402–1469.

## Formalization notes

- **Theorem 5.3 (`\label{linear}`, lines 1402–1410)**: The coordinate inequality holds for every
  vertex `i ∈ V(G)`, whereas the bidirectional equality characterization requires `1 ≤ G.degree i`
  (an isolated vertex `d_i = 0` forces `x_i = 0`, attaining `0 = 0` without vanishing off `N(i)`);
  moreover, `λ(G)^{k/(k-1)}` denotes `|λ(G)|^{k/(k-1)}` since `k` is even and `λ(G) ≤ -1 < 0`.
- **Theorem 5.4 (`\label{linear+}`, line 1453)**: Typographical slip `x_i = 0` for `x_j = 0` in
  the non-neighbor clause; see `README.md#formalization-notes` Item 6.
-/

public section

namespace Papers.arxiv_2306_14244

open scoped Finset Hypergraph

variable {k : ℕ} {V : Type*}

private lemma sum_pow_eq_one_of_even [Fintype V] {x : V → ℝ} (hk_even : Even k)
    (hx : x ∈ lpNormSphere k V) : ∑ i : V, x i ^ k = 1 := by
  simpa [hk_even.pow_abs] using mem_lpNormSphere_iff.mp hx
private lemma rpow_natCast_inv_cancel {a : ℝ} (ha : 0 ≤ a) {m : ℕ} (hm : 1 ≤ m) :
    (a ^ m) ^ (1 / (m : ℝ)) = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha,
    mul_one_div_cancel (Nat.cast_pos.mpr hm).ne', Real.rpow_one]
private lemma rpow_inv_natCast_cancel {a : ℝ} (ha : 0 ≤ a) {m : ℕ} (hm : 1 ≤ m) :
    (a ^ (1 / (m : ℝ))) ^ m = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha,
    one_div_mul_cancel (Nat.cast_pos.mpr hm).ne', Real.rpow_one]
private lemma minHEigenvalue_le_neg_one_of_nonempty [Fintype V] (hk_even : Even k) (hk : 2 ≤ k)
    {G : TauCeti.UniformHypergraph k V} (hne : G.edges.Nonempty) :
    hypergraphMinHEigenvalue G ≤ -1 := by
  rw [hypergraphMinHEigenvalue_def]
  exact G.toHypergraph.minHEigenvalue_le_neg_one hk_even hk G.isUniform_toHypergraph
    (by
      rw [← G.toHypergraph.card_edgeFinset, edgeFinset_toHypergraph]
      exact Finset.one_le_card.mpr hne)
private lemma neighborFinset_subset_erase [Fintype V] [DecidableEq V]
    (G : TauCeti.UniformHypergraph k V) (i : V) :
    G.primalGraph.neighborFinset i ⊆ Finset.univ.erase i := fun j hj ↦
  Finset.mem_erase.mpr ⟨((SimpleGraph.mem_neighborFinset G.primalGraph i j).mp hj).ne',
    Finset.mem_univ j⟩

/-! ### Section 1: Theorem 5.3 (`\label{linear}`, `\eqref{Eq-22-5-25}`) -/

private lemma sum_pow_le_pow_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) {m : ℕ} (hm : 1 ≤ m) : ∑ a ∈ s, f a ^ m ≤ (∑ a ∈ s, f a) ^ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (by omega : m ≠ 0)]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hft : ∀ b ∈ t, 0 ≤ f b := fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have hadd := Real.add_rpow_le_rpow_add (hf a (Finset.mem_insert_self a t))
      (Finset.sum_nonneg hft) (by exact_mod_cast hm : (1 : ℝ) ≤ m)
    simp only [Real.rpow_natCast] at hadd; linarith [ih hft]
private lemma abs_sum_eq_sum_abs_iff_mul_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    |∑ a ∈ s, f a| = ∑ a ∈ s, |f a| ↔ ∀ a ∈ s, ∀ b ∈ s, 0 ≤ f a * f b := by
  constructor
  · intro heq a ha b hb; by_contra hlt; push Not at hlt
    have hab : a ≠ b := by rintro rfl; linarith [mul_self_nonneg (f a)]
    have hpair : |f a + f b| < |f a| + |f b| := by
      have : 0 ≤ |f a| * |f b| := by positivity
      have : (f a + f b) ^ 2 < (|f a| + |f b|) ^ 2 := by nlinarith [sq_abs (f a), sq_abs (f b)]
      nlinarith [sq_abs (f a + f b), abs_nonneg (f a + f b), abs_nonneg (f a), abs_nonneg (f b)]
    classical
    have hb_er : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
    have hf_eq : ∑ c ∈ s, f c = (f a + f b) + ∑ c ∈ (s.erase a).erase b, f c := by
      rw [← Finset.add_sum_erase s f ha, ← Finset.add_sum_erase (s.erase a) f hb_er, add_assoc]
    have ha_eq : ∑ c ∈ s, |f c| = (|f a| + |f b|) + ∑ c ∈ (s.erase a).erase b, |f c| := by
      rw [← Finset.add_sum_erase s (fun c ↦ |f c|) ha,
        ← Finset.add_sum_erase (s.erase a) (fun c ↦ |f c|) hb_er, add_assoc]
    linarith [(hf_eq ▸ abs_add_le _ _).trans_lt
      ((add_lt_add_of_lt_of_le hpair (Finset.abs_sum_le_sum_abs f _)).trans_eq ha_eq.symm)]
  · intro hnn; by_cases hall : ∀ a ∈ s, 0 ≤ f a
    · exact (abs_of_nonneg (Finset.sum_nonneg hall)).trans
        (Finset.sum_congr rfl fun a ha ↦ (abs_of_nonneg (hall a ha)).symm)
    · push Not at hall; obtain ⟨a₀, ha₀, _⟩ := hall
      have hle0 : ∀ b ∈ s, f b ≤ 0 := fun b hb ↦ by nlinarith [hnn a₀ ha₀ b hb]
      exact (abs_of_nonpos (Finset.sum_nonpos hle0)).trans
        ((Finset.sum_neg_distrib f).symm.trans
          (Finset.sum_congr rfl fun b hb ↦ (abs_of_nonpos (hle0 b hb)).symm))
private lemma prod_rpow_erase_pow [DecidableEq V] (hk_even : Even k) (hk : 2 ≤ k)
    (x : V → ℝ) (e : Finset V) (i : V) :
    (∏ w ∈ e.erase i, (x w ^ k) ^ (1 / ((k : ℝ) - 1))) ^ (k - 1) =
      |edgeMonomial x (e.erase i)| ^ k := by
  have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  exact (Finset.prod_pow _ _ _).symm.trans ((Finset.prod_congr rfl fun w _ ↦ by
    rw [← hsub, rpow_inv_natCast_cancel (hk_even.pow_nonneg (x w)) (by omega),
      ← hk_even.pow_abs (x w)])
    |>.trans (by rw [edgeMonomial_apply, Finset.abs_prod, Finset.prod_pow]))
private lemma linear_chain_ineq [Fintype V] [DecidableEq V] (hk_even : Even k) (hk : 2 ≤ k)
    {G : TauCeti.UniformHypergraph k V} (hLin : G.IsLinear) (hne : G.edges.Nonempty)
    {x : V → ℝ} (hx : IsLeastEigenvector G x) (i : V) (hd : 1 ≤ G.degree i) :
    let d : ℝ := (G.degree i : ℝ)
    let L : ℝ := |hypergraphMinHEigenvalue G| ^ ((k : ℝ) / ((k : ℝ) - 1))
    let b : Finset V → ℝ := fun e ↦ edgeMonomial x (e.erase i)
    let A : Finset V → ℝ := fun e ↦ (1 / ((k : ℝ) - 1)) * ∑ w ∈ e.erase i, x w ^ k
    (L * x i ^ k ≤ d * (∑ e ∈ G.incEdges i, A e ^ (k - 1)) ^ ((1 : ℝ) / ((k : ℝ) - 1)) ∧
      d * (∑ e ∈ G.incEdges i, A e ^ (k - 1)) ^ ((1 : ℝ) / ((k : ℝ) - 1)) ≤
        d * ∑ e ∈ G.incEdges i, A e ∧
      d * ∑ e ∈ G.incEdges i, A e =
        (d / ((k : ℝ) - 1)) * ∑ j ∈ G.primalGraph.neighborFinset i, x j ^ k ∧
      (d / ((k : ℝ) - 1)) * ∑ j ∈ G.primalGraph.neighborFinset i, x j ^ k ≤
        (d / ((k : ℝ) - 1)) * (1 - x i ^ k)) ∧
    (|∑ e ∈ G.incEdges i, b e| ≤ ∑ e ∈ G.incEdges i, |b e| ∧
      (∑ e ∈ G.incEdges i, |b e|) ^ k ≤ d ^ (k - 1) * ∑ e ∈ G.incEdges i, |b e| ^ k ∧
      ∀ e ∈ G.incEdges i, |b e| ^ k ≤ A e ^ (k - 1)) ∧
    (|hypergraphMinHEigenvalue G| * |x i| ^ (k - 1)) ^ k = (L * x i ^ k) ^ (k - 1) ∧
    |hypergraphMinHEigenvalue G| * |x i| ^ (k - 1) = |∑ e ∈ G.incEdges i, b e| := by
  rcases (isLeastEigenvector_iff G x).mp hx with ⟨hx_sph, hx_eig⟩
  have hsum1 := sum_pow_eq_one_of_even hk_even hx_sph
  have hlam_neg := minHEigenvalue_le_neg_one_of_nonempty hk_even hk hne
  have hlam_pos : 0 < |hypergraphMinHEigenvalue G| := by rw [abs_of_neg (by linarith)]; linarith
  have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by rw [← hk1_cast]; exact Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (G.degree i : ℝ) := Nat.cast_pos.mpr hd
  let d : ℝ := (G.degree i : ℝ)
  let L : ℝ := |hypergraphMinHEigenvalue G| ^ ((k : ℝ) / ((k : ℝ) - 1))
  let b : Finset V → ℝ := fun e ↦ edgeMonomial x (e.erase i)
  let A : Finset V → ℝ := fun e ↦ (1 / ((k : ℝ) - 1)) * ∑ w ∈ e.erase i, x w ^ k
  have hA_nn : ∀ e ∈ G.incEdges i, 0 ≤ A e := fun e _ ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ ↦ hk_even.pow_nonneg (x w))
  have heig_i : |hypergraphMinHEigenvalue G| * |x i| ^ (k - 1) = |∑ e ∈ G.incEdges i, b e| := by
    have hci := congrFun hx_eig.2 i
    rw [contract_adjTensor_eq (by omega), Pi.smul_apply, smul_eq_mul,
      Hypermatrix.powVec_apply] at hci
    have habs := congrArg abs hci; rw [abs_mul, abs_pow] at habs; exact habs.symm
  have hstep1 := Finset.abs_sum_le_sum_abs b (G.incEdges i)
  have hstep2 : (∑ e ∈ G.incEdges i, |b e|) ^ k ≤ d ^ (k - 1) * ∑ e ∈ G.incEdges i, |b e| ^ k := by
    have hj := Real.pow_arith_mean_le_arith_mean_pow (G.incEdges i) (fun _ ↦ 1 / d) (fun e ↦ |b e|)
      (fun _ _ ↦ by positivity) (by rw [Finset.sum_const, ← TauCeti.UniformHypergraph.degree_def,
        nsmul_eq_mul, mul_one_div_cancel hd_pos.ne']) (fun _ _ ↦ abs_nonneg _) k
    rw [← Finset.mul_sum, ← Finset.mul_sum, mul_pow, one_div, inv_pow] at hj
    have hmul := mul_le_mul_of_nonneg_left hj (pow_nonneg hd_pos.le k)
    have hdk : d ^ k = d ^ (k - 1) * d := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hd_pos.ne'), one_mul, hdk,
      mul_assoc (d ^ (k - 1)), ← mul_assoc d, mul_inv_cancel₀ hd_pos.ne', one_mul] at hmul
    exact hmul
  have hstep3 : ∀ e ∈ G.incEdges i, |b e| ^ k ≤ A e ^ (k - 1) := fun e he ↦ by
    rcases TauCeti.UniformHypergraph.mem_incEdges_iff.mp he with ⟨heG, hie⟩
    have ham := Real.geom_mean_le_arith_mean_weighted (e.erase i) (fun _ ↦ 1 / ((k : ℝ) - 1))
      (fun w ↦ x w ^ k) (fun _ _ ↦ by positivity) (by rw [Finset.sum_const,
        Finset.card_erase_of_mem hie, G.edge_card e heG, nsmul_eq_mul, hk1_cast,
        mul_one_div_cancel hk1_pos.ne']) (fun w _ ↦ hk_even.pow_nonneg (x w))
    rw [← Finset.mul_sum] at ham
    have hpow := pow_le_pow_left₀ (Finset.prod_nonneg fun w _ ↦
      Real.rpow_nonneg (hk_even.pow_nonneg (x w)) _) ham (k - 1)
    rwa [prod_rpow_erase_pow hk_even hk x e i] at hpow
  have hL_pow : (|hypergraphMinHEigenvalue G| * |x i| ^ (k - 1)) ^ k = (L * x i ^ k) ^ (k - 1) := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (k - 1) k,
      show |x i| ^ (k * (k - 1)) = x i ^ (k * (k - 1)) by rw [pow_mul, pow_mul, hk_even.pow_abs],
      show |hypergraphMinHEigenvalue G| ^ k = L ^ (k - 1) by
        dsimp only [L]; rw [← Real.rpow_natCast |hypergraphMinHEigenvalue G|,
          ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hlam_pos.le, hk1_cast,
          div_mul_cancel₀ _ hk1_pos.ne']]
  have hcomb_pow : (L * x i ^ k) ^ (k - 1) ≤ d ^ (k - 1) * ∑ e ∈ G.incEdges i, A e ^ (k - 1) :=
    ((by rw [← heig_i, hL_pow] : (L * x i ^ k) ^ (k - 1) = |∑ e ∈ G.incEdges i, b e| ^ k).trans_le
      ((pow_le_pow_left₀ (abs_nonneg _) hstep1 k).trans (hstep2.trans
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep3) (pow_nonneg hd_pos.le _)))))
  have hstep_rpow : L * x i ^ k ≤
      d * (∑ e ∈ G.incEdges i, A e ^ (k - 1)) ^ ((1 : ℝ) / ((k : ℝ) - 1)) := by
    have hLx_nn : 0 ≤ L * x i ^ k :=
      mul_nonneg (Real.rpow_nonneg hlam_pos.le _) (hk_even.pow_nonneg (x i))
    have h1 := Real.rpow_le_rpow (pow_nonneg hLx_nn _) hcomb_pow
      (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) - 1))
    rwa [← hk1_cast, rpow_natCast_inv_cancel hLx_nn (by omega),
      Real.mul_rpow (pow_nonneg hd_pos.le _)
        (Finset.sum_nonneg fun e he ↦ pow_nonneg (hA_nn e he) _),
      rpow_natCast_inv_cancel hd_pos.le (by omega), hk1_cast] at h1
  have hdisj : (G.incEdges i : Set (Finset V)).PairwiseDisjoint (·.erase i) := by
    intro e₁ he₁ e₂ he₂ hne
    rcases TauCeti.UniformHypergraph.mem_incEdges_iff.mp he₁ with ⟨he₁M, hi₁⟩
    rcases TauCeti.UniformHypergraph.mem_incEdges_iff.mp he₂ with ⟨he₂M, hi₂⟩
    exact Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ hne (hLin.eq_of_mem_of_ne
      (Finset.mem_erase.mp hw₁).1 he₁M he₂M (Finset.mem_erase.mp hw₁).2 hi₁
      (Finset.mem_erase.mp hw₂).2 hi₂)
  refine ⟨⟨hstep_rpow, mul_le_mul_of_nonneg_left (by
    have hr := Real.rpow_le_rpow (Finset.sum_nonneg fun e he ↦ pow_nonneg (hA_nn e he) _)
      (sum_pow_le_pow_sum (G.incEdges i) hA_nn (by omega : 1 ≤ k - 1))
      (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) - 1))
    rwa [← hk1_cast, rpow_natCast_inv_cancel (Finset.sum_nonneg hA_nn) (by omega), hk1_cast] at hr)
    hd_pos.le, by
      dsimp only [A]
      rw [← Finset.mul_sum, G.primalGraph_neighborFinset_eq_biUnion i, Finset.sum_biUnion hdisj]
      ring, mul_le_mul_of_nonneg_left (by
    have := Finset.sum_le_sum_of_subset_of_nonneg (neighborFinset_subset_erase G i)
      fun j _ _ ↦ hk_even.pow_nonneg (x j)
    linarith [Finset.add_sum_erase Finset.univ (fun j ↦ x j ^ k) (Finset.mem_univ i)])
    (by positivity)⟩, ⟨hstep1, hstep2, hstep3⟩, hL_pow, heig_i⟩

/-- Upper bound on the `k`-th power of every coordinate of a least eigenvector of a nonempty
even-order linear `k`-uniform hypergraph (`2 ≤ k`). -/
theorem leastEigenvector_coord_pow_le_of_isLinear [Fintype V] [DecidableEq V] (hk_even : Even k)
    (hk : 2 ≤ k) {G : TauCeti.UniformHypergraph k V} (hLin : G.IsLinear) (hne : G.edges.Nonempty)
    {x : V → ℝ} (hx : IsLeastEigenvector G x) (i : V) :
    x i ^ k ≤ (G.degree i : ℝ) /
      ((G.degree i : ℝ) + ((k : ℝ) - 1) *
        |hypergraphMinHEigenvalue G| ^ ((k : ℝ) / ((k : ℝ) - 1))) := by
  have hlam_neg := minHEigenvalue_le_neg_one_of_nonempty hk_even hk hne
  have hlam_pos : 0 < |hypergraphMinHEigenvalue G| := by rw [abs_of_neg (by linarith)]; linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  rcases Nat.eq_zero_or_pos (G.degree i) with hd0 | hd
  · rcases (isLeastEigenvector_iff G x).mp hx with ⟨_, hx_eig⟩
    have hci := congrFun hx_eig.2 i
    rw [contract_adjTensor_eq (by omega), show G.incEdges i = ∅ from
      Finset.card_eq_zero.mp (G.degree_def i ▸ hd0), Finset.sum_empty, Pi.smul_apply, smul_eq_mul,
      Hypermatrix.powVec_apply] at hci
    rw [(mul_eq_zero.mp hci.symm).elim (fun h ↦ by linarith) eq_zero_of_pow_eq_zero,
      zero_pow (by omega), hd0, Nat.cast_zero, zero_div]
  · obtain ⟨⟨h1, h2, h3, h4⟩, _, _, _⟩ := linear_chain_ineq hk_even hk hLin hne hx i hd
    have hden_pos : 0 < (G.degree i : ℝ) + ((k : ℝ) - 1) *
        |hypergraphMinHEigenvalue G| ^ ((k : ℝ) / ((k : ℝ) - 1)) := by
      have : (0 : ℝ) ≤ (G.degree i : ℝ) := Nat.cast_nonneg _
      have := Real.rpow_pos_of_pos hlam_pos ((k : ℝ) / ((k : ℝ) - 1)); nlinarith
    rw [le_div_iff₀ hden_pos]
    have hmul := mul_le_mul_of_nonneg_left (h1.trans (h2.trans (h3.trans_le h4))) hk1_pos.le
    have : ((k : ℝ) - 1) * (((G.degree i : ℝ) / ((k : ℝ) - 1)) * (1 - x i ^ k)) =
        (G.degree i : ℝ) * (1 - x i ^ k) := by field_simp [hk1_pos.ne']
    linarith

/-- Equality characterization for the coordinate upper bound of a least eigenvector of an
even-order linear `k`-uniform hypergraph at a non-isolated vertex `i` (`1 ≤ G.degree i`). -/
theorem leastEigenvector_coord_pow_eq_iff_of_isLinear [Fintype V] [DecidableEq V] (hk_even : Even k)
    (hk : 2 ≤ k) {G : TauCeti.UniformHypergraph k V} (hLin : G.IsLinear) (hne : G.edges.Nonempty)
    {x : V → ℝ} (hx : IsLeastEigenvector G x) {i : V} (hd : 1 ≤ G.degree i) :
    x i ^ k = (G.degree i : ℝ) /
        ((G.degree i : ℝ) + ((k : ℝ) - 1) *
          |hypergraphMinHEigenvalue G| ^ ((k : ℝ) / ((k : ℝ) - 1))) ↔
      (∀ j : V, j ≠ i →
        (G.primalGraph.Adj j i →
          x j ^ k = |hypergraphMinHEigenvalue G| ^ ((k : ℝ) / ((k : ℝ) - 1)) * x i ^ k /
            (G.degree i : ℝ) ^ 2) ∧
        (¬ G.primalGraph.Adj j i → x j = 0)) ∧
      (∀ e₁ ∈ G.incEdges i, ∀ e₂ ∈ G.incEdges i,
        0 ≤ edgeMonomial x (e₁.erase i) * edgeMonomial x (e₂.erase i)) := by
  have hlam_neg := minHEigenvalue_le_neg_one_of_nonempty hk_even hk hne
  have hlam_pos : 0 < |hypergraphMinHEigenvalue G| := by rw [abs_of_neg (by linarith)]; linarith
  have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by rw [← hk1_cast]; exact Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (G.degree i : ℝ) := Nat.cast_pos.mpr hd
  let d : ℝ := (G.degree i : ℝ)
  let L : ℝ := |hypergraphMinHEigenvalue G| ^ ((k : ℝ) / ((k : ℝ) - 1))
  have hL_pos : 0 < L := Real.rpow_pos_of_pos hlam_pos _
  have hden_pos : 0 < d + ((k : ℝ) - 1) * L := by nlinarith
  have hsum1 := sum_pow_eq_one_of_even hk_even ((isLeastEigenvector_iff G x).mp hx).1
  constructor
  · intro heq
    obtain ⟨⟨h1, h2, h3, h4⟩, ⟨hs1, hs2, hs3⟩, hL_pow, heig_i⟩ :=
      linear_chain_ineq hk_even hk hLin hne hx i hd
    let b : Finset V → ℝ := fun e ↦ edgeMonomial x (e.erase i)
    let A : Finset V → ℝ := fun e ↦ (1 / ((k : ℝ) - 1)) * ∑ w ∈ e.erase i, x w ^ k
    have hA_nn : ∀ e ∈ G.incEdges i, 0 ≤ A e := fun e _ ↦
      mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ ↦ hk_even.pow_nonneg (x w))
    have hchain_eq : L * x i ^ k = (d / ((k : ℝ) - 1)) * (1 - x i ^ k) := by
      have hmul := (eq_div_iff hden_pos.ne').mp heq; field_simp [hk1_pos.ne']; linarith
    have heq1 : L * x i ^ k =
        d * (∑ e ∈ G.incEdges i, A e ^ (k - 1)) ^ ((1 : ℝ) / ((k : ℝ) - 1)) := by linarith
    have hsum_nb : ∑ j ∈ G.primalGraph.neighborFinset i, x j ^ k = 1 - x i ^ k :=
      mul_left_cancel₀ (div_pos hd_pos hk1_pos).ne' (by linarith)
    have hnot_adj_zero : ∀ j : V, j ≠ i → ¬ G.primalGraph.Adj j i → x j = 0 := fun j hji hna ↦ by
      have hsdiff0 : ∑ v ∈ (Finset.univ.erase i) \ G.primalGraph.neighborFinset i, x v ^ k = 0 := by
        linarith [Finset.sum_sdiff (neighborFinset_subset_erase G i) (f := fun v ↦ x v ^ k),
          Finset.add_sum_erase Finset.univ (fun v ↦ x v ^ k) (Finset.mem_univ i)]
      exact eq_zero_of_pow_eq_zero ((Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦
        hk_even.pow_nonneg (x v)).mp hsdiff0 j (Finset.mem_sdiff.mpr
          ⟨Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩,
            fun hm ↦ hna ((SimpleGraph.mem_neighborFinset G.primalGraph i j).mp hm).symm⟩))
    have hpow_eq : (L * x i ^ k) ^ (k - 1) = d ^ (k - 1) * ∑ e ∈ G.incEdges i, A e ^ (k - 1) := by
      rw [heq1, mul_pow, ← hk1_cast, rpow_inv_natCast_cancel
        (Finset.sum_nonneg fun e he ↦ pow_nonneg (hA_nn e he) _) (by omega)]
    have := pow_le_pow_left₀ (abs_nonneg _) hs1 k
    have := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hs3) (pow_nonneg hd_pos.le (k - 1))
    have hbase_eq : |∑ e ∈ G.incEdges i, b e| ^ k =
        d ^ (k - 1) * ∑ e ∈ G.incEdges i, A e ^ (k - 1) := by rw [← heig_i, hL_pow, hpow_eq]
    have heq_step1 : |∑ e ∈ G.incEdges i, b e| = ∑ e ∈ G.incEdges i, |b e| :=
      (pow_left_inj₀ (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (by omega : k ≠ 0)).mp (by linarith)
    have heq_step2 : (∑ e ∈ G.incEdges i, |b e|) ^ k =
        d ^ (k - 1) * ∑ e ∈ G.incEdges i, |b e| ^ k := by linarith
    have heq_step3 : ∀ e ∈ G.incEdges i, |b e| ^ k = A e ^ (k - 1) := by
      have hsum_eq : ∑ e ∈ G.incEdges i, |b e| ^ k = ∑ e ∈ G.incEdges i, A e ^ (k - 1) :=
        mul_left_cancel₀ (pow_ne_zero _ hd_pos.ne') (by linarith)
      intro e he; by_contra hne_e
      linarith [Finset.sum_lt_sum hs3 ⟨e, he, lt_of_le_of_ne (hs3 e he) hne_e⟩]
    have hconst_b : ∀ e₁ ∈ G.incEdges i, ∀ e₂ ∈ G.incEdges i, |b e₁| = |b e₂| := by
      have hk_gt : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
      refine (strictConvexOn_rpow hk_gt).map_sum_eq_iff_of_pos
        (w := fun _ ↦ 1 / d) (p := fun e ↦ |b e|)
        (fun _ _ ↦ by positivity) (by
          rw [Finset.sum_const, ← TauCeti.UniformHypergraph.degree_def,
            nsmul_eq_mul, mul_one_div_cancel hd_pos.ne'])
        (fun _ _ ↦ abs_nonneg _) |>.mp ?_
      have hdk : d ^ k = d ^ (k - 1) * d := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      simp only [smul_eq_mul, Real.rpow_natCast, ← Finset.mul_sum, mul_pow, one_div, inv_pow]
      rw [heq_step2, hdk, mul_inv, mul_comm (d ^ (k - 1))⁻¹, mul_assoc,
        ← mul_assoc (d ^ (k - 1))⁻¹, inv_mul_cancel₀ (pow_ne_zero _ hd_pos.ne'), one_mul]
    have hconst_A : ∀ e₁ ∈ G.incEdges i, ∀ e₂ ∈ G.incEdges i, A e₁ = A e₂ := fun e₁ he₁ e₂ he₂ ↦
      (pow_left_inj₀ (hA_nn e₁ he₁) (hA_nn e₂ he₂) (by omega : k - 1 ≠ 0)).mp
        (by rw [← heq_step3 e₁ he₁, ← heq_step3 e₂ he₂, hconst_b e₁ he₁ e₂ he₂])
    have hconst_edge : ∀ e ∈ G.incEdges i, ∀ w ∈ e.erase i, x w ^ k = A e := fun e he w hw ↦ by
      rcases TauCeti.UniformHypergraph.mem_incEdges_iff.mp he with ⟨heG, hie⟩
      have ham_eq : ∏ u ∈ e.erase i, (x u ^ k) ^ (1 / ((k : ℝ) - 1)) =
          ∑ u ∈ e.erase i, (1 / ((k : ℝ) - 1)) * x u ^ k := by
        have hb := (pow_left_inj₀ (Finset.prod_nonneg fun u _ ↦
          Real.rpow_nonneg (hk_even.pow_nonneg (x u)) _) (hA_nn e he) (by omega : k - 1 ≠ 0)).mp
          ((prod_rpow_erase_pow hk_even hk x e i).trans (heq_step3 e he))
        simpa [A, ← Finset.mul_sum] using hb
      simpa [A, ← Finset.mul_sum] using (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos'
        (e.erase i) (fun _ ↦ 1 / ((k : ℝ) - 1)) (fun u ↦ x u ^ k) (fun _ _ ↦ by positivity)
        (by rw [Finset.sum_const, Finset.card_erase_of_mem hie, G.edge_card e heG, nsmul_eq_mul,
          hk1_cast, mul_one_div_cancel hk1_pos.ne']) (fun u _ ↦ hk_even.pow_nonneg (x u))).mp
        ham_eq w hw
    refine ⟨fun j hji ↦ ⟨fun hadj ↦ ?_, hnot_adj_zero j hji⟩,
      (abs_sum_eq_sum_abs_iff_mul_nonneg (G.incEdges i) b).mp heq_step1⟩
    obtain ⟨e₀, he₀_inc, hj_er⟩ := Finset.mem_biUnion.mp (G.primalGraph_neighborFinset_eq_biUnion i
      ▸ (SimpleGraph.mem_neighborFinset G.primalGraph i j).mpr hadj.symm)
    have hsum_nb_val : 1 - x i ^ k = (((k : ℝ) - 1) * d) * A e₀ := by
      rw [← hsum_nb, Finset.sum_congr rfl fun u hu ↦ by
          obtain ⟨eu, heu, huer⟩ :=
            Finset.mem_biUnion.mp (G.primalGraph_neighborFinset_eq_biUnion i ▸ hu)
          rw [hconst_edge eu heu u huer, hconst_A eu heu e₀ he₀_inc],
        Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
        hLin.primalGraph_degree_eq (by omega) i, nsmul_eq_mul, Nat.cast_mul, hk1_cast]
    rw [hsum_nb_val] at hchain_eq
    have : (d / ((k : ℝ) - 1)) * ((((k : ℝ) - 1) * d) * A e₀) = d ^ 2 * A e₀ := by
      field_simp [hk1_pos.ne']
    rw [hconst_edge e₀ he₀_inc j hj_er, eq_div_iff (pow_ne_zero 2 hd_pos.ne')]; linarith
  · rintro ⟨hcoords, _⟩
    have hsum_rest : ∑ j ∈ Finset.univ.erase i, x j ^ k =
        ∑ j ∈ G.primalGraph.neighborFinset i, x j ^ k :=
      (Finset.sum_subset (neighborFinset_subset_erase G i) fun j hj hnot ↦ by
        rw [(hcoords j (Finset.mem_erase.mp hj).1).2 fun hadj ↦
          hnot ((SimpleGraph.mem_neighborFinset G.primalGraph i j).mpr hadj.symm),
          zero_pow (by omega)]).symm
    have hsum_eq : 1 = x i ^ k + (((k : ℝ) - 1) * d) * (L * x i ^ k / d ^ 2) := by
      calc (1 : ℝ) = x i ^ k + ∑ j ∈ G.primalGraph.neighborFinset i, x j ^ k := by
            rw [← hsum_rest, Finset.add_sum_erase Finset.univ (fun v ↦ x v ^ k) (Finset.mem_univ i),
              hsum1]
        _ = x i ^ k + (((k : ℝ) - 1) * d) * (L * x i ^ k / d ^ 2) := by
            rw [Finset.sum_congr rfl fun j hj ↦
                (hcoords j ((SimpleGraph.mem_neighborFinset G.primalGraph i j).mp hj).symm.ne).1
                  ((SimpleGraph.mem_neighborFinset G.primalGraph i j).mp hj).symm,
              Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
              hLin.primalGraph_degree_eq (by omega) i, nsmul_eq_mul, Nat.cast_mul, hk1_cast]
    rw [eq_div_iff hden_pos.ne']; have hmul := congrArg (· * d) hsum_eq
    have : (((k : ℝ) - 1) * d) * (L * x i ^ k / d ^ 2) * d = ((k : ℝ) - 1) * L * x i ^ k := by
      have hd_ne : d ≠ 0 := hd_pos.ne'; field_simp [hd_ne]
    linarith

/-! ### Section 5: Theorem 5.4 (`\label{linear+}`) -/

private lemma linear_degree_le_div [Fintype V] [DecidableEq V] {n : ℕ} (hn : Fintype.card V = n)
    (hk : 2 ≤ k) {G : TauCeti.UniformHypergraph k V} (hLin : G.IsLinear) (i : V) :
    (G.degree i : ℝ) ≤ ((n : ℝ) - 1) / ((k : ℝ) - 1) := by
  have hcard := Finset.card_le_card (neighborFinset_subset_erase G i)
  rw [SimpleGraph.card_neighborFinset_eq_degree, hLin.primalGraph_degree_eq (by omega) i,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, hn] at hcard
  have hn1 : 1 ≤ n := by rw [← hn]; exact Fintype.card_pos_iff.mpr ⟨i⟩
  have hcast : (((k - 1) * G.degree i : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hcard
  rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub hn1, Nat.cast_one] at hcast
  exact (le_div_iff₀ (by have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
                         linarith)).mpr (by linarith)

private lemma degree_le_one_of_isLinear_minHEigenvalue_eq_neg_one [Fintype V] [DecidableEq V]
    (hk_even : Even k) (hk4 : 4 ≤ k) {G : TauCeti.UniformHypergraph k V} (hLin : G.IsLinear)
    (hlam : hypergraphMinHEigenvalue G = -1) (v : V) : G.degree v ≤ 1 := by
  by_contra hgt; push Not at hgt; have : Nonempty V := ⟨v⟩
  obtain ⟨e₁, he₁_inc, e₂, he₂_inc, he_ne⟩ := Finset.one_lt_card.mp (G.degree_def v ▸ hgt)
  rcases TauCeti.UniformHypergraph.mem_incEdges_iff.mp he₁_inc with ⟨he₁, hv₁⟩
  rcases TauCeti.UniformHypergraph.mem_incEdges_iff.mp he₂_inc with ⟨he₂, hv₂⟩
  have hdisj : Disjoint (e₁.erase v) (e₂.erase v) := Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦
    he_ne (hLin.eq_of_mem_of_ne (Finset.mem_erase.mp hw₁).1 he₁ he₂ (Finset.mem_erase.mp hw₁).2 hv₁
      (Finset.mem_erase.mp hw₂).2 hv₂)
  have hcard1 : #(e₁.erase v) = k - 1 := by rw [Finset.card_erase_of_mem hv₁, G.edge_card e₁ he₁]
  have hcard2 : #(e₂.erase v) = k - 1 := by rw [Finset.card_erase_of_mem hv₂, G.edge_card e₂ he₂]
  obtain ⟨a₁, ha₁⟩ := Finset.card_pos.mp (by omega : 0 < #(e₁.erase v))
  obtain ⟨a₂, ha₂⟩ := Finset.card_pos.mp (by omega : 0 < #(e₂.erase v))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let c : ℝ := (1 / (k : ℝ)) ^ (1 / (k : ℝ)); let d : ℝ := (1 / (2 * (k : ℝ))) ^ (1 / (k : ℝ))
  have hck : c ^ k = 1 / (k : ℝ) := rpow_inv_natCast_cancel (by positivity) (by omega)
  have hdk : d ^ k = 1 / (2 * (k : ℝ)) := rpow_inv_natCast_cancel (by positivity) (by omega)
  let y : V → ℝ := fun w ↦ if w = v then c else if w = a₁ ∨ w = a₂ then -d
    else if w ∈ e₁ ∪ e₂ then d else 0
  have hy_sph : y ∈ lpNormSphere k V := by
    rw [lpNormSphere_eq_lpUnitSphere_of_even hk_even, Hypermatrix.mem_lpUnitSphere_iff]
    have hpow : ∀ w : V, y w ^ k = if w = v then 1 / (k : ℝ)
        else if w ∈ (e₁ ∪ e₂).erase v then 1 / (2 * (k : ℝ)) else 0 := fun w ↦ by
      by_cases hwv : w = v
      · simp [y, hwv, hck]
      · by_cases hwa : w = a₁ ∨ w = a₂
        · have hwU : w ∈ (e₁ ∪ e₂).erase v := hwa.elim
            (fun h ↦ Finset.mem_erase.mpr
              ⟨hwv, Finset.mem_union_left _ (Finset.mem_erase.mp (h ▸ ha₁)).2⟩)
            (fun h ↦ Finset.mem_erase.mpr
              ⟨hwv, Finset.mem_union_right _ (Finset.mem_erase.mp (h ▸ ha₂)).2⟩)
          simp only [y, ite_eq_right hwv, ite_eq_left hwa, ite_eq_left hwU, hk_even.neg_pow, hdk]
        · by_cases hw12 : w ∈ e₁ ∪ e₂
          · simp only [y, ite_eq_right hwv, ite_eq_right hwa, ite_eq_left hw12,
              ite_eq_left (Finset.mem_erase.mpr ⟨hwv, hw12⟩), hdk]
          · simp only [y, ite_eq_right hwv, ite_eq_right hwa, ite_eq_right hw12,
              ite_eq_right (fun h : w ∈ (e₁ ∪ e₂).erase v ↦ hw12 (Finset.mem_erase.mp h).2),
              zero_pow (by omega : k ≠ 0)]
    have hU_card : #((e₁ ∪ e₂).erase v) = 2 * (k - 1) := by
      rw [show (e₁ ∪ e₂).erase v = e₁.erase v ∪ e₂.erase v by ext w; simp; tauto,
        Finset.card_union_of_disjoint hdisj, hcard1, hcard2]; omega
    simp_rw [hpow]; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v), ite_eq_left rfl,
      ← Finset.sum_subset (Finset.erase_subset_erase v (Finset.subset_univ _)) (fun w hw hnot ↦ by
        rw [ite_eq_right (Finset.mem_erase.mp hw).1, ite_eq_right hnot]),
      Finset.sum_congr rfl (fun w hw ↦ by
        rw [ite_eq_right (Finset.mem_erase.mp hw).1, ite_eq_left hw]),
      Finset.sum_const, hU_card, nsmul_eq_mul]
    push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; field_simp [hk_pos.ne']; ring
  have hmon_other : ∀ e ∈ G.edges, e ≠ e₁ → e ≠ e₂ → edgeMonomial y e = 0 := fun e he h1 h2 ↦ by
    obtain ⟨w, hwe, hw12⟩ := Finset.not_subset.mp (fun hsub ↦ by
      have : #e ≤ #(e ∩ e₁) + #(e ∩ e₂) :=
        (by rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsub] :
          #e = #((e ∩ e₁) ∪ (e ∩ e₂))).trans_le (Finset.card_union_le _ _)
      have := hLin.card_inter_le_one he he₁ h1; have := hLin.card_inter_le_one he he₂ h2
      have := G.edge_card e he; omega)
    exact (edgeMonomial_apply y e).trans (Finset.prod_eq_zero hwe (by
      simp only [y, ite_eq_right (fun h : w = v ↦ hw12 (h ▸ Finset.mem_union_left _ hv₁)),
        ite_eq_right (fun h : w = a₁ ∨ w = a₂ ↦ h.elim
          (fun h1 ↦ hw12 (Finset.mem_union_left _ (Finset.mem_erase.mp (h1 ▸ ha₁)).2))
          (fun h2 ↦ hw12 (Finset.mem_union_right _ (Finset.mem_erase.mp (h2 ▸ ha₂)).2))),
        ite_eq_right hw12]))
  have hmon_eval : ∀ (e : Finset V) (a : V), v ∈ e → a ∈ e.erase v → #(e.erase v) = k - 1 →
      e ⊆ e₁ ∪ e₂ → (a = a₁ ∨ a = a₂) → (∀ w ∈ (e.erase v).erase a, ¬ (w = a₁ ∨ w = a₂)) →
      edgeMonomial y e = -(c * d ^ (k - 1)) := fun e a hv ha hce hsub hmem hrest ↦ by
    rw [edgeMonomial_apply, ← Finset.mul_prod_erase e y hv,
      ← Finset.mul_prod_erase (e.erase v) y ha,
      Finset.prod_congr rfl fun w hw ↦ show y w = d by
        rcases Finset.mem_erase.mp (Finset.mem_erase.mp hw).2 with ⟨hwv, hwe⟩
        simp only [y, ite_eq_right hwv, ite_eq_right (hrest w hw), ite_eq_left (hsub hwe)],
      Finset.prod_const, Finset.card_erase_of_mem ha, hce]
    simp only [y, ↓reduceIte, ite_eq_right (Finset.mem_erase.mp ha).1, ite_eq_left hmem]
    rw [show -(c * d ^ (k - 1)) = -(c * (d * d ^ (k - 1 - 1))) by
      rw [← pow_succ', show k - 1 - 1 + 1 = k - 1 by omega]]; ring
  have heval_y : (adjTensor G).eval y = -(2 * (k : ℝ) * c * d ^ (k - 1)) := by
    rw [eval_adjTensor_eq (by omega),
      ← Finset.sum_subset (Finset.insert_subset_iff.mpr ⟨he₁, Finset.singleton_subset_iff.mpr he₂⟩)
        (fun e he hnot ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          exact hmon_other e he hnot.1 hnot.2), Finset.sum_pair he_ne,
      hmon_eval e₁ a₁ hv₁ ha₁ hcard1 Finset.subset_union_left (Or.inl rfl) fun w hw h ↦
        h.elim (Finset.mem_erase.mp hw).1
          (fun h2 ↦ Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hw).2 (h2 ▸ ha₂)),
      hmon_eval e₂ a₂ hv₂ ha₂ hcard2 Finset.subset_union_right (Or.inr rfl) fun w hw h ↦
        h.elim (fun h1 ↦ Finset.disjoint_left.mp hdisj (h1 ▸ ha₁) (Finset.mem_erase.mp hw).2)
          (Finset.mem_erase.mp hw).1]; ring
  have hpow_gt : (1 : ℝ) < (2 * (k : ℝ) * c * d ^ (k - 1)) ^ k := by
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm (k - 1) k, pow_mul, hck, hdk,
      show (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 by rw [← pow_succ, Nat.sub_add_cancel (by omega)],
      show (k : ℝ) ^ k = (k : ℝ) ^ (k - 1) * (k : ℝ) by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)], div_pow, one_pow, mul_pow]
    have h2ne : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
    have hkne : (k : ℝ) ^ (k - 1) ≠ 0 := by positivity
    rw [show (2 : ℝ) ^ (k - 1) * 2 * ((k : ℝ) ^ (k - 1) * (k : ℝ)) * (1 / (k : ℝ)) *
        (1 / ((2 : ℝ) ^ (k - 1) * (k : ℝ) ^ (k - 1))) = 2 by
      field_simp [hk_pos.ne', h2ne, hkne]]; norm_num
  have hval_gt : 1 < 2 * (k : ℝ) * c * d ^ (k - 1) := by
    by_contra hle; push Not at hle
    have := pow_le_pow_left₀ (by positivity) hle k; rw [one_pow] at this; linarith
  have hmin_le := (hypergraphMinHEigenvalue_le_eval_le_spectralRadius_of_even hk_even (by omega)
    G hy_sph).1
  rw [hlam, heval_y] at hmin_le; linarith

private lemma complete_of_two_uniform_maxDegree_minHEigenvalue_eq_neg_one [Fintype V]
    [DecidableEq V] {n : ℕ} (hn : Fintype.card V = n) [Nonempty V]
    {G : TauCeti.UniformHypergraph 2 V} (hlam : hypergraphMinHEigenvalue G = -1)
    (hmax : (G.maxDegree : ℝ) = (n : ℝ) - 1) : ∀ u w : V, u ≠ w → G.primalGraph.Adj u w := by
  have hn1 : 1 ≤ n := by rw [← hn]; exact Fintype.card_pos
  have hmax_nat : G.maxDegree = n - 1 :=
    Nat.cast_injective (R := ℝ) (by rw [Nat.cast_sub hn1, Nat.cast_one]; exact hmax)
  obtain ⟨v₀, _, hv₀⟩ := Finset.mem_image.mp (Finset.max'_mem (Finset.univ.image G.degree)
    (Finset.univ_nonempty.image G.degree))
  have hv₀_deg : G.degree v₀ = n - 1 := hv₀.trans (G.maxDegree_def ▸ hmax_nat)
  have hLin2 : G.IsLinear := TauCeti.UniformHypergraph.isLinear_iff_card_inter_le_one.mpr
    fun e₁ he₁ e₂ he₂ hne ↦ by
      by_contra hgt
      have h1 : e₁ ∩ e₂ = e₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
        (by rw [G.edge_card e₁ he₁]; omega)
      exact hne (Finset.eq_of_subset_of_card_le (h1 ▸ Finset.inter_subset_right)
        (by rw [G.edge_card e₁ he₁, G.edge_card e₂ he₂]))
  have hv₀_adj : ∀ u : V, u ≠ v₀ → G.primalGraph.Adj v₀ u := by
    have hcard : #(G.primalGraph.neighborFinset v₀) = #(Finset.univ.erase v₀) := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hLin2.primalGraph_degree_eq (by decide) v₀,
        Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, hn, hv₀_deg]; omega
    exact fun u huv ↦ (SimpleGraph.mem_neighborFinset G.primalGraph v₀ u).mp
      ((Finset.eq_of_subset_of_card_le (neighborFinset_subset_erase G v₀) hcard.ge).symm ▸
        Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩)
  intro u w huw
  by_cases huv : u = v₀
  · subst huv; exact hv₀_adj w huw.symm
  · by_cases hwv : w = v₀
    · subst hwv; exact (hv₀_adj u huv).symm
    · by_contra hna
      have hmem_pair : ∀ a b : V, ({a, b} : Finset V) ∈ G.edges ↔ G.primalGraph.Adj a b := fun a b ↦
        by rw [TauCeti.UniformHypergraph.primalGraph_adj]
           exact ⟨fun hm ↦ ⟨by rintro rfl; have := G.edge_card _ hm; simp at this,
               {a, b}, hm, by simp, by simp⟩, fun ⟨hne, e, he, ha, hb⟩ ↦ by
             rwa [Finset.eq_of_subset_of_card_le
               (Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩)
               (by rw [G.edge_card e he, Finset.card_pair hne])]⟩
      let y : V → ℝ := fun z ↦
        if z = v₀ then -(Real.sqrt (1 / 2)) else if z = u ∨ z = w then 1 / 2 else 0
      have hy_sph : y ∈ lpNormSphere 2 V := by
        rw [lpNormSphere_eq_lpUnitSphere_of_even even_two, Hypermatrix.mem_lpUnitSphere_iff,
          ← Finset.sum_subset (Finset.subset_univ ({v₀, u, w} : Finset V)) (fun z _ hnot ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            simp [y, hnot.1, hnot.2.1, hnot.2.2]),
          Finset.sum_insert (by simp [Ne.symm huv, Ne.symm hwv]), Finset.sum_pair huw]
        simp only [y, ↓reduceIte, ite_eq_right huv, ite_eq_right hwv, true_or, or_true, neg_sq,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
      have heval_y : (adjTensor G).eval y = -(2 * Real.sqrt (1 / 2)) := by
        rw [eval_adjTensor_eq (by decide)]
        have h1 : ({v₀, u} : Finset V) ∈ G.edges := (hmem_pair v₀ u).mpr (hv₀_adj u huv)
        have h2 : ({v₀, w} : Finset V) ∈ G.edges := (hmem_pair v₀ w).mpr (hv₀_adj w hwv)
        have hpair_ne : ({v₀, u} : Finset V) ≠ {v₀, w} := fun hEq ↦ by
          have : u ∈ ({v₀, w} : Finset V) := hEq ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact this.elim huv huw
        have hsub2 : ({({v₀, u} : Finset V), {v₀, w}} : Finset (Finset V)) ⊆ G.edges :=
          Finset.insert_subset_iff.mpr ⟨h1, Finset.singleton_subset_iff.mpr h2⟩
        rw [← Finset.sum_subset hsub2 (fun e he hnot ↦ ?_), Finset.sum_pair hpair_ne]
        · rw [edgeMonomial_apply, edgeMonomial_apply, Finset.prod_pair (Ne.symm huv),
            Finset.prod_pair (Ne.symm hwv)]
          simp only [y, ↓reduceIte, ite_eq_right huv, ite_eq_right hwv, true_or, or_true]; ring
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          by_cases hsub3 : e ⊆ ({v₀, u, w} : Finset V)
          · exfalso; obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (G.edge_card e he)
            have ha := hsub3 (by simp : a ∈ ({a, b} : Finset V))
            have hb := hsub3 (by simp : b ∈ ({a, b} : Finset V))
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
            exacts [hab rfl, hnot.1 rfl, hnot.2 rfl, hnot.1 (Finset.pair_comm a b), hab rfl,
              hna ((hmem_pair a b).mp he), hnot.2 (Finset.pair_comm a b),
              hna ((hmem_pair a b).mp he).symm, hab rfl]
          · obtain ⟨z, hze, hz3⟩ := Finset.not_subset.mp hsub3
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz3
            exact (edgeMonomial_apply y e).trans
              (Finset.prod_eq_zero hze (by simp [y, hz3.1, hz3.2.1, hz3.2.2]))
      have hmin_le := (hypergraphMinHEigenvalue_le_eval_le_spectralRadius_of_even even_two
        (le_refl 2) G hy_sph).1
      rw [hlam, heval_y] at hmin_le
      have : (1 : ℝ) < (2 * Real.sqrt (1 / 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
      nlinarith [Real.sqrt_nonneg (1 / 2 : ℝ)]

/-- Upper bound on `maxLeastEigenvectorCoord G` for any nonempty even-order linear `k`-uniform
hypergraph (`2 ≤ k`) on `n` vertices. -/
theorem maxLeastEigenvectorCoord_le_of_isLinear [Fintype V] {n : ℕ} (hn : Fintype.card V = n)
    (hk_even : Even k) (hk : 2 ≤ k) {G : TauCeti.UniformHypergraph k V}
    (hLin : G.IsLinear) (hne : G.edges.Nonempty) :
    maxLeastEigenvectorCoord G ≤
      (((n : ℝ) - 1) / ((n : ℝ) - 1 + ((k : ℝ) - 1) ^ 2)) ^ (1 / (k : ℝ)) := by
  classical
  obtain ⟨e₀, he₀⟩ := hne
  have : Nonempty V := by
    obtain ⟨v, _⟩ := Finset.card_pos.mp (by rw [G.edge_card e₀ he₀]; omega); exact ⟨v⟩
  have hk_le_n : k ≤ n := by rw [← hn, ← G.edge_card e₀ he₀]; exact Finset.card_le_univ e₀
  obtain ⟨⟨x, hx, i, hxi⟩, _, hc_pos⟩ :=
    exists_isLeastEigenvector_coord_eq_maxLeastEigenvectorCoord hk_even hk G
  have h1 := leastEigenvector_coord_pow_le_of_isLinear hk_even hk hLin ⟨e₀, he₀⟩ hx i
  have hdeg_le := linear_degree_le_div hn hk hLin i
  have hlam_ge : 1 ≤ |hypergraphMinHEigenvalue G| := by
    have := minHEigenvalue_le_neg_one_of_nonempty hk_even hk ⟨e₀, he₀⟩
    rw [abs_of_neg (by linarith)]; linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hk.trans hk_le_n)
    linarith
  let d : ℝ := (G.degree i : ℝ); let D : ℝ := ((n : ℝ) - 1) / ((k : ℝ) - 1)
  let L : ℝ := |hypergraphMinHEigenvalue G| ^ ((k : ℝ) / ((k : ℝ) - 1))
  have hD_pos : 0 < D := div_pos hn1_pos hk1_pos
  have hL_ge : 1 ≤ L := Real.one_le_rpow hlam_ge (by positivity)
  have hden1 : 0 < d + ((k : ℝ) - 1) * L := by have : 0 ≤ d := Nat.cast_nonneg _; nlinarith
  have hfrac : d / (d + ((k : ℝ) - 1) * L) ≤ D / (D + ((k : ℝ) - 1)) := by
    rw [div_le_div_iff₀ hden1 (by linarith)]
    have h1' : d * ((k : ℝ) - 1) ≤ D * ((k : ℝ) - 1) :=
      mul_le_mul_of_nonneg_right hdeg_le hk1_pos.le
    have h2' : 0 ≤ D * ((k : ℝ) - 1) * (L - 1) := by positivity
    linarith
  have hD_simp : D / (D + ((k : ℝ) - 1)) = ((n : ℝ) - 1) / ((n : ℝ) - 1 + ((k : ℝ) - 1) ^ 2) := by
    dsimp only [D]; have hne' : (n : ℝ) - 1 + ((k : ℝ) - 1) ^ 2 ≠ 0 := by positivity
    field_simp [hk1_pos.ne', hne']
  have hr := Real.rpow_le_rpow (pow_nonneg hc_pos.le k)
    (hxi ▸ h1.trans (hfrac.trans_eq hD_simp)) (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
  rwa [rpow_natCast_inv_cancel hc_pos.le (by omega)] at hr

/-- Equality characterization for `maxLeastEigenvectorCoord G` in an even-order linear `k`-uniform
hypergraph (`2 ≤ k`) on `n` vertices. -/
theorem maxLeastEigenvectorCoord_eq_iff_of_isLinear [Fintype V] [DecidableEq V] [Nonempty V]
    {n : ℕ} (hn : Fintype.card V = n) (hk_even : Even k) (hk : 2 ≤ k)
    {G : TauCeti.UniformHypergraph k V} (hLin : G.IsLinear) (hne : G.edges.Nonempty) :
    maxLeastEigenvectorCoord G =
        (((n : ℝ) - 1) / ((n : ℝ) - 1 + ((k : ℝ) - 1) ^ 2)) ^ (1 / (k : ℝ)) ↔
      hypergraphMinHEigenvalue G = -1 ∧
      (G.maxDegree : ℝ) = ((n : ℝ) - 1) / ((k : ℝ) - 1) ∧
      ∃ x : V → ℝ, IsLeastEigenvector G x ∧ ∃ i : V,
        (∀ j : V, j ≠ i →
          (G.primalGraph.Adj j i →
            x j ^ k = x i ^ k / (((n : ℝ) - 1) / ((k : ℝ) - 1)) ^ ((k : ℝ) / ((k : ℝ) - 1))) ∧
          (¬ G.primalGraph.Adj j i → x j = 0)) ∧
        (∀ e₁ ∈ G.incEdges i, ∀ e₂ ∈ G.incEdges i,
          0 ≤ edgeMonomial x (e₁.erase i) * edgeMonomial x (e₂.erase i)) := by
  obtain ⟨e₀, he₀⟩ := hne
  have hk_le_n : k ≤ n := by rw [← hn, ← G.edge_card e₀ he₀]; exact Finset.card_le_univ e₀
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hk.trans hk_le_n)
    linarith
  let D : ℝ := ((n : ℝ) - 1) / ((k : ℝ) - 1)
  have hD_pos : 0 < D := div_pos hn1_pos hk1_pos
  have hD_simp : D / (D + ((k : ℝ) - 1)) = ((n : ℝ) - 1) / ((n : ℝ) - 1 + ((k : ℝ) - 1) ^ 2) := by
    dsimp only [D]; have hne' : (n : ℝ) - 1 + ((k : ℝ) - 1) ^ 2 ≠ 0 := by positivity
    field_simp [hk1_pos.ne', hne']
  have hdeg_and_pow : hypergraphMinHEigenvalue G = -1 → (G.maxDegree : ℝ) = D →
      (∀ i : V, (G.degree i : ℝ) = D) ∧ D ^ ((k : ℝ) / ((k : ℝ) - 1)) = D ^ 2 := by
    intro hlam hmax
    rcases (show k = 2 ∨ 4 ≤ k by rcases hk_even with ⟨m, rfl⟩; omega) with rfl | hk4
    · have hD_n1 : D = (n : ℝ) - 1 := by dsimp only [D]; norm_num
      rw [hD_n1] at hmax ⊢
      have hall := complete_of_two_uniform_maxDegree_minHEigenvalue_eq_neg_one hn hlam hmax
      refine ⟨fun i ↦ ?_, by norm_num⟩
      have hnb : G.primalGraph.neighborFinset i = Finset.univ.erase i := by
        ext j; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ,
          and_true]; exact ⟨fun h ↦ h.ne', fun h ↦ hall i j h.symm⟩
      have hdeg : G.degree i = n - 1 := by
        have h := hLin.primalGraph_degree_eq (by decide) i
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, hn] at h; omega
      rw [hdeg, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    · have hle1 := degree_le_one_of_isLinear_minHEigenvalue_eq_neg_one hk_even hk4 hLin hlam
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [G.edge_card e₀ he₀]; omega)
      have hdv : 1 ≤ G.degree v := G.degree_def v ▸ Finset.one_le_card.mpr
        ⟨e₀, TauCeti.UniformHypergraph.mem_incEdges_iff.mpr ⟨he₀, hv⟩⟩
      have hD1 : D = 1 := by
        rw [← hmax, le_antisymm (G.maxDegree_le_of_forall_degree_le hle1)
          (hdv.trans (G.degree_le_maxDegree v)), Nat.cast_one]
      have hnk : n = k := Nat.cast_injective (R := ℝ) (by
        have := (div_eq_one_iff_eq hk1_pos.ne').mp hD1; linarith)
      have he0_univ := Finset.eq_univ_of_card e₀ (by rw [G.edge_card e₀ he₀, hn, hnk])
      refine ⟨fun i ↦ ?_, by rw [hD1, Real.one_rpow, one_pow]⟩
      have hdi : 1 ≤ G.degree i := G.degree_def i ▸ Finset.one_le_card.mpr
        ⟨e₀, TauCeti.UniformHypergraph.mem_incEdges_iff.mpr ⟨he₀, he0_univ ▸ Finset.mem_univ i⟩⟩
      rw [le_antisymm (hle1 i) hdi, Nat.cast_one, hD1]
  constructor
  · intro heq
    obtain ⟨⟨x, hx, i, hxi⟩, _, _⟩ :=
      exists_isLeastEigenvector_coord_eq_maxLeastEigenvectorCoord hk_even hk G
    have hpow_eq : x i ^ k = D / (D + ((k : ℝ) - 1)) := by
      rw [hD_simp, hxi, heq, rpow_inv_natCast_cancel (by positivity) (by omega)]
    have h1 := leastEigenvector_coord_pow_le_of_isLinear hk_even hk hLin ⟨e₀, he₀⟩ hx i
    have hdeg_le := linear_degree_le_div hn hk hLin i
    have hlam_le := minHEigenvalue_le_neg_one_of_nonempty hk_even hk ⟨e₀, he₀⟩
    have hlam_ge : 1 ≤ |hypergraphMinHEigenvalue G| := by rw [abs_of_neg (by linarith)]; linarith
    let d : ℝ := (G.degree i : ℝ)
    let L : ℝ := |hypergraphMinHEigenvalue G| ^ ((k : ℝ) / ((k : ℝ) - 1))
    have hL_ge : 1 ≤ L := Real.one_le_rpow hlam_ge (by positivity)
    have hden1 : 0 < d + ((k : ℝ) - 1) * L := by have : 0 ≤ d := Nat.cast_nonneg _; nlinarith
    have hden2 : 0 < D + ((k : ℝ) - 1) := by linarith
    have hfrac_le : d / (d + ((k : ℝ) - 1) * L) ≤ D / (D + ((k : ℝ) - 1)) := by
      rw [div_le_div_iff₀ hden1 hden2]
      have h1' : d * ((k : ℝ) - 1) ≤ D * ((k : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right hdeg_le hk1_pos.le
      have h2' : 0 ≤ D * ((k : ℝ) - 1) * (L - 1) := by positivity
      linarith
    have hfrac_eq := le_antisymm hfrac_le (hpow_eq ▸ h1)
    have hcross := (div_eq_div_iff hden1.ne' hden2.ne').mp hfrac_eq
    have hd_eq_D : d = D := by
      by_contra hne_d
      have h1' : d * ((k : ℝ) - 1) < D * ((k : ℝ) - 1) :=
        mul_lt_mul_of_pos_right (lt_of_le_of_ne hdeg_le hne_d) hk1_pos
      have h2' : 0 ≤ D * ((k : ℝ) - 1) * (L - 1) := by positivity
      linarith
    have hL_eq1 : L = 1 := by
      rw [hd_eq_D] at hcross
      have : L - 1 = 0 := (mul_eq_zero.mp (by linarith : D * ((k : ℝ) - 1) * (L - 1) = 0))
        |>.resolve_left (mul_pos hD_pos hk1_pos).ne'
      linarith
    have hlam_eq : hypergraphMinHEigenvalue G = -1 := by
      have habs1 : |hypergraphMinHEigenvalue G| = 1 := by
        by_contra hne1; linarith [Real.one_lt_rpow (lt_of_le_of_ne hlam_ge (Ne.symm hne1))
          (by positivity : (0 : ℝ) < (k : ℝ) / ((k : ℝ) - 1))]
      rw [abs_of_neg (by linarith)] at habs1; linarith
    have hmax_eq : (G.maxDegree : ℝ) = D := le_antisymm
      (by obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (Finset.max'_mem (Finset.univ.image G.degree)
            (Finset.univ_nonempty.image G.degree))
          rw [G.maxDegree_def, ← hv]; exact linear_degree_le_div hn hk hLin v)
      (by rw [← hd_eq_D]; exact Nat.cast_le.mpr (G.degree_le_maxDegree i))
    have hdi_pos : 1 ≤ G.degree i := by
      by_contra h0; have hd0 : G.degree i = 0 := by omega
      have : d = 0 := by simp [d, hd0]
      linarith
    obtain ⟨hcoords, hsigns⟩ := (leastEigenvector_coord_pow_eq_iff_of_isLinear hk_even hk hLin
      ⟨e₀, he₀⟩ hx hdi_pos).mp (hpow_eq.trans hfrac_eq.symm)
    obtain ⟨_, hD_pow⟩ := hdeg_and_pow hlam_eq hmax_eq
    refine ⟨hlam_eq, hmax_eq, x, hx, i, fun j hji ↦ ⟨fun hadj ↦ ?_, (hcoords j hji).2⟩, hsigns⟩
    have hj := (hcoords j hji).1 hadj; change x j ^ k = L * x i ^ k / d ^ 2 at hj
    rw [hj, hL_eq1, one_mul, hd_eq_D, hD_pow]
  · rintro ⟨hlam_eq, hmax_eq, x, hx, i, hcoords, hsigns⟩
    obtain ⟨hdeg_all, hD_pow⟩ := hdeg_and_pow hlam_eq hmax_eq
    have hdi_pos : 1 ≤ G.degree i := by
      by_contra h0; have hd0 : G.degree i = 0 := by omega
      have : (0 : ℝ) = D := by simpa [hd0] using hdeg_all i
      linarith
    have hL_eq1 : |hypergraphMinHEigenvalue G| ^ ((k : ℝ) / ((k : ℝ) - 1)) = 1 := by
      rw [hlam_eq, abs_neg, abs_one, Real.one_rpow]
    have hxi_pow : x i ^ k = ((n : ℝ) - 1) / ((n : ℝ) - 1 + ((k : ℝ) - 1) ^ 2) := by
      have h53 := (leastEigenvector_coord_pow_eq_iff_of_isLinear hk_even hk hLin ⟨e₀, he₀⟩ hx
        hdi_pos).mpr ⟨fun j hji ↦ ⟨fun hadj ↦ ?_, (hcoords j hji).2⟩, hsigns⟩
      · rw [hdeg_all i, hL_eq1, mul_one, hD_simp] at h53; exact h53
      · rw [(hcoords j hji).1 hadj, hL_eq1, one_mul, hdeg_all i, hD_pow]
    obtain ⟨_, hcoord_le, hc_pos⟩ :=
      exists_isLeastEigenvector_coord_eq_maxLeastEigenvectorCoord hk_even hk G
    have hpow_ge : ((n : ℝ) - 1) / ((n : ℝ) - 1 + ((k : ℝ) - 1) ^ 2) ≤
        maxLeastEigenvectorCoord G ^ k := by
      rw [← hxi_pow, ← hk_even.pow_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord_le x hx i) k
    have hr := Real.rpow_le_rpow (by positivity) hpow_ge (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
    rw [rpow_natCast_inv_cancel hc_pos.le (by omega)] at hr
    exact le_antisymm (maxLeastEigenvectorCoord_le_of_isLinear hn hk_even hk hLin ⟨e₀, he₀⟩) hr

end Papers.arxiv_2306_14244
