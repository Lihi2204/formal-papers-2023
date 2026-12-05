module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nemanja Draganić, Abhishek Methuku, David
   Munhá Correia, Benny Sudakov, "Cycles with many chords", arXiv:2306.09157,
   https://arxiv.org/abs/2306.09157, DOI: https://doi.org/10.1002/rsa.21207. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09157.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import PaperLib.Probability.MarkovChain.CheegerMixing
import PaperLib.Probability.RandomWalk.ElectricalNetwork.Basic
import PaperLib.Probability.RandomWalk.ElectricalNetwork.Dirichlet

/-!
# Spectral Mixing and Cheeger Bounds for Random Walks (Section 2.2)

This module proves the spectral mixing and conductance inequalities of Section 2.2 of
Draganić–Methuku–Munhá Correia–Sudakov (2024), *Cycles with many chords*:

* `lemma_markovchain` (Lemma 2.7): bipartite random-walk transition-probability bound in terms of
  `eigenvalue2`.
* `thm_lovasz_cheeger` (Theorem 2.9): Cheeger-type upper bound
  `eigenvalue2 G h2 ≤ 1 - (conductance G) ^ 2 / 8` bridged through
  `ProbabilityTheory.Kernel.IsReversible.half_sq_bottleneckRatio_le_spectralGap`.
* `lemma_boundingconductance` (Lemma 2.10): conductance lower bound `lam / K ≤ conductance G` for
  `K`-almost-regular `λ`-expanders.
* `cor_mixingtime` (Corollary 2.11): explicit exponential mixing bound for bipartite
  `K`-almost-regular `λ`-expanders.
* `hasMixingTime_mono`, `mixing_time_set_upper`, `mixing_time_point_lower`,
  `mixing_time_of_expander`, and `cor_mixing_time_for_sets` (Corollary 2.13).
-/

public section

namespace Papers.arxiv_2306_09157

open Finset SimpleGraph MeasureTheory ProbabilityTheory Matrix

section SpectralHelpers

variable {V : Type*} [Fintype V]

private lemma degree_pos_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (h2 : 2 ≤ Fintype.card V) (v : V) : 0 < G.degree v := by
  classical
  obtain ⟨u, w, huw⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
  have hex : ∃ x : V, x ≠ v := by
    by_cases hv : u = v
    · exact ⟨w, fun h => huw (hv.trans h.symm)⟩
    · exact ⟨u, hv⟩
  obtain ⟨x, hxv⟩ := hex
  obtain ⟨p⟩ := hconn v x
  cases p with
  | nil => exact absurd rfl hxv
  | @cons _ y _ hvy _ =>
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨y, by simpa [SimpleGraph.mem_neighborFinset] using hvy⟩

private lemma edgeFinset_card_pos_of_deg_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    (h1 : 1 ≤ Fintype.card V) (hd : ∀ v : V, 0 < G.degree v) : 0 < G.edgeFinset.card := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := hne
  have hsum : 0 < ∑ v : V, G.degree v :=
    Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨v₀, Finset.mem_univ v₀, hd v₀⟩
  rw [G.sum_degrees_eq_twice_card_edges] at hsum
  omega

private lemma avgDegree_pos_of_deg_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    (h1 : 1 ≤ Fintype.card V) (hd : ∀ v : V, 0 < G.degree v) : 0 < avgDegree G := by
  rw [avgDegree_def]
  have hm : 0 < G.edgeFinset.card := edgeFinset_card_pos_of_deg_pos h1 hd
  positivity

private lemma walkMatrix_pow_eq_normAdjMatrix_pow [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hd : ∀ v : V, 0 < G.degree v) (k : ℕ) (v u : V) :
    ((walkMatrix G) ^ k) v u =
      (Real.sqrt (G.degree u : ℝ) / Real.sqrt (G.degree v : ℝ)) *
        ((normAdjMatrix G) ^ k) v u := by
  induction k generalizing v with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split_ifs with h
    · subst h
      have hpos : (0 : ℝ) < Real.sqrt (G.degree v : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hd v))
      rw [div_self hpos.ne', one_mul]
    · simp
  | succ k ih =>
    simp only [pow_succ', Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [ih w, walkMatrix_apply, normAdjMatrix_apply]
    split_ifs with hadj
    · have hdv : (0 : ℝ) < (G.degree v : ℝ) := Nat.cast_pos.mpr (hd v)
      have hdw : (0 : ℝ) < (G.degree w : ℝ) := Nat.cast_pos.mpr (hd w)
      have hsv : Real.sqrt (G.degree v : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hdv).ne'
      have hsw : Real.sqrt (G.degree w : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hdw).ne'
      rw [Real.sqrt_mul hdv.le]
      field_simp [hdv.ne', hsv, hsw]
      rw [Real.sq_sqrt hdv.le]
      ring
    · simp

private lemma normAdjMatrix_quad_form (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v : V, 0 < G.degree v) (x : V → ℝ) :
    (∑ v : V, x v ^ 2) - ∑ v : V, x v * (normAdjMatrix G *ᵥ x) v =
      (1 / 2 : ℝ) * ∑ v : V, ∑ u : V,
        if G.Adj v u then
          (x v / Real.sqrt (G.degree v : ℝ) - x u / Real.sqrt (G.degree u : ℝ)) ^ 2
        else 0 := by
  have hexpand :
      (∑ v : V, ∑ u : V,
        if G.Adj v u then
          (x v / Real.sqrt (G.degree v : ℝ) - x u / Real.sqrt (G.degree u : ℝ)) ^ 2
        else 0) =
      (∑ v : V, ∑ u : V, if G.Adj v u then x v ^ 2 / (G.degree v : ℝ) else 0) +
      (∑ v : V, ∑ u : V, if G.Adj v u then x u ^ 2 / (G.degree u : ℝ) else 0) -
      2 * (∑ v : V, ∑ u : V,
        if G.Adj v u then
          x v * x u / Real.sqrt ((G.degree v : ℝ) * (G.degree u : ℝ))
        else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs with hadj
    · have hdv : (0 : ℝ) ≤ (G.degree v : ℝ) := Nat.cast_nonneg _
      have hdu : (0 : ℝ) ≤ (G.degree u : ℝ) := Nat.cast_nonneg _
      rw [sub_sq, div_pow, div_pow, Real.sq_sqrt hdv, Real.sq_sqrt hdu, Real.sqrt_mul hdv]
      ring
    · ring
  have hterm1 :
      (∑ v : V, ∑ u : V, if G.Adj v u then x v ^ 2 / (G.degree v : ℝ) else 0) =
        ∑ v : V, x v ^ 2 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun u => G.Adj v u)).card = G.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
    rw [hcard]
    have hdv : (G.degree v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hd v).ne'
    field_simp [hdv]
  have hterm2 :
      (∑ v : V, ∑ u : V, if G.Adj v u then x u ^ 2 / (G.degree u : ℝ) else 0) =
        ∑ u : V, x u ^ 2 := by
    rw [Finset.sum_comm]
    have hsymm : ∀ u v : V, G.Adj v u ↔ G.Adj u v := fun u v => G.adj_comm v u
    simp_rw [hsymm]
    exact hterm1
  have hterm3 :
      (∑ v : V, ∑ u : V,
        if G.Adj v u then
          x v * x u / Real.sqrt ((G.degree v : ℝ) * (G.degree u : ℝ))
        else 0) =
        ∑ v : V, x v * (normAdjMatrix G *ᵥ x) v := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [normAdjMatrix_apply]
    split_ifs <;> ring
  rw [hexpand, hterm1, hterm2, hterm3]
  ring

private lemma normAdjMatrix_mulVec_stationarySqrt (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v : V, 0 < G.degree v) :
    normAdjMatrix G *ᵥ (fun v => Real.sqrt (stationaryWeight G v)) =
      fun v => Real.sqrt (stationaryWeight G v) := by
  ext v
  rw [Matrix.mulVec, dotProduct]
  have hne : Nonempty V := ⟨v⟩
  have hm : (0 : ℝ) < 2 * (G.edgeFinset.card : ℝ) := by
    have := edgeFinset_card_pos_of_deg_pos Fintype.card_pos hd; positivity
  have hdv : (0 : ℝ) < (G.degree v : ℝ) := Nat.cast_pos.mpr (hd v)
  have hsum :
      (∑ u : V, normAdjMatrix G v u * Real.sqrt (stationaryWeight G u)) =
        ∑ u : V, if G.Adj v u then
          1 / Real.sqrt (2 * (G.edgeFinset.card : ℝ) * (G.degree v : ℝ))
        else 0 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [normAdjMatrix_apply, stationaryWeight_def]
    split_ifs with hadj
    · have hdu : (0 : ℝ) < (G.degree u : ℝ) := Nat.cast_pos.mpr (hd u)
      rw [Real.sqrt_div hdu.le, Real.sqrt_mul hdv.le, Real.sqrt_mul hm.le]
      have hsu : Real.sqrt (G.degree u : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hdu).ne'
      field_simp [hsu]
    · simp
  rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun u => G.Adj v u)).card = G.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
  rw [hcard, stationaryWeight_def, Real.sqrt_div hdv.le, Real.sqrt_mul hm.le]
  have hsv : Real.sqrt (G.degree v : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hdv).ne'
  have hsm : Real.sqrt (2 * (G.edgeFinset.card : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
  field_simp [hsv, hsm]
  rw [Real.sq_sqrt hdv.le]

private lemma normAdjMatrix_eigenvector_one_eq_smul (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (h2 : 2 ≤ Fintype.card V) {x : V → ℝ}
    (hx : normAdjMatrix G *ᵥ x = x) :
    ∃ c : ℝ, ∀ v : V, x v = c * Real.sqrt (stationaryWeight G v) := by
  have hd : ∀ v : V, 0 < G.degree v := degree_pos_of_connected hconn h2
  have hm : (0 : ℝ) < 2 * (G.edgeFinset.card : ℝ) := by
    have := edgeFinset_card_pos_of_deg_pos (by omega) hd; positivity
  have hquad := normAdjMatrix_quad_form G hd x
  rw [hx] at hquad
  have hzero :
      (∑ v : V, ∑ u : V,
        if G.Adj v u then
          (x v / Real.sqrt (G.degree v : ℝ) - x u / Real.sqrt (G.degree u : ℝ)) ^ 2
        else 0) = 0 := by
    have hsub : (∑ v : V, x v ^ 2) - ∑ v : V, x v * x v = 0 := by
      simp_rw [sq]; exact sub_self _
    linarith
  have hadj_eq : ∀ v u : V, G.Adj v u →
      x v / Real.sqrt (G.degree v : ℝ) = x u / Real.sqrt (G.degree u : ℝ) := by
    intro v u hvu
    have hnn1 : ∀ a ∈ (Finset.univ : Finset V), 0 ≤ ∑ b : V,
        if G.Adj a b then
          (x a / Real.sqrt (G.degree a : ℝ) - x b / Real.sqrt (G.degree b : ℝ)) ^ 2
        else 0 := fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    have hv0 := (Finset.sum_eq_zero_iff_of_nonneg hnn1).mp hzero v (Finset.mem_univ v)
    have hnn2 : ∀ b ∈ (Finset.univ : Finset V), 0 ≤
        if G.Adj v b then
          (x v / Real.sqrt (G.degree v : ℝ) - x b / Real.sqrt (G.degree b : ℝ)) ^ 2
        else 0 := fun _ _ => by split_ifs <;> positivity
    have hvu0 := (Finset.sum_eq_zero_iff_of_nonneg hnn2).mp hv0 u (Finset.mem_univ u)
    simp only [hvu, ↓reduceIte] at hvu0
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hvu0)
  have hwalk_eq : ∀ {a b : V} (p : G.Walk a b),
      x a / Real.sqrt (G.degree a : ℝ) = x b / Real.sqrt (G.degree b : ℝ) := by
    intro a b p
    induction p with
    | nil => rfl
    | cons hstep _ ih => exact (hadj_eq _ _ hstep).trans ih
  obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine ⟨(x v₀ / Real.sqrt (G.degree v₀ : ℝ)) * Real.sqrt (2 * (G.edgeFinset.card : ℝ)), ?_⟩
  intro v
  obtain ⟨p⟩ := hconn v₀ v
  have hp := hwalk_eq p
  have hdv : (0 : ℝ) < (G.degree v : ℝ) := Nat.cast_pos.mpr (hd v)
  have hsv : Real.sqrt (G.degree v : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hdv).ne'
  have hsm : Real.sqrt (2 * (G.edgeFinset.card : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
  rw [stationaryWeight_def, Real.sqrt_div hdv.le]
  calc x v = (x v / Real.sqrt (G.degree v : ℝ)) * Real.sqrt (G.degree v : ℝ) := by
        field_simp [hsv]
    _ = (x v₀ / Real.sqrt (G.degree v₀ : ℝ)) * Real.sqrt (G.degree v : ℝ) := by rw [← hp]
    _ = (x v₀ / Real.sqrt (G.degree v₀ : ℝ)) * Real.sqrt (2 * (G.edgeFinset.card : ℝ)) *
          (Real.sqrt (G.degree v : ℝ) / Real.sqrt (2 * (G.edgeFinset.card : ℝ))) := by
        field_simp [hsm]

private lemma normAdjMatrix_mulVec_eigenbasis [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : Fin (Fintype.card V)) :
    let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_normAdjMatrix G)
    let b := hT.eigenvectorBasis (finrank_euclideanSpace (𝕜 := ℝ) (ι := V))
    normAdjMatrix G *ᵥ (b i : V → ℝ) =
      ((isHermitian_normAdjMatrix G).eigenvalues₀ i) • (b i : V → ℝ) := by
  intro hT b
  simpa only [Matrix.toLpLin_apply, WithLp.ofLp_smul, RCLike.ofReal_real_eq_id, id_eq,
      Matrix.IsHermitian.eigenvalues₀] using
    congrArg WithLp.ofLp (hT.apply_eigenvectorBasis (finrank_euclideanSpace (𝕜 := ℝ) (ι := V)) i)

private lemma normAdjMatrix_pow_entry_eq_sum_eigenbasis [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (v u : V) :
    let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_normAdjMatrix G)
    let b := hT.eigenvectorBasis (finrank_euclideanSpace (𝕜 := ℝ) (ι := V))
    let lam := (isHermitian_normAdjMatrix G).eigenvalues₀
    ((normAdjMatrix G) ^ k) v u = ∑ i : Fin (Fintype.card V), lam i ^ k * b i v * b i u := by
  intro hT b lam
  have hmul : ∀ (m : ℕ) (i : Fin (Fintype.card V)),
      (normAdjMatrix G) ^ m *ᵥ (b i : V → ℝ) = (lam i ^ m) • (b i : V → ℝ) := by
    intro m i
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
        normAdjMatrix_mulVec_eigenbasis G i, smul_smul, pow_succ', mul_comm]
  have hrepr :
      (Pi.single u (1 : ℝ) : V → ℝ) = ∑ i : Fin (Fintype.card V), (b i u) • (b i : V → ℝ) := by
    have hE := (b.sum_repr' (EuclideanSpace.single u (1 : ℝ))).symm
    have hcoeff : ∀ i : Fin (Fintype.card V),
        inner ℝ (b i) (EuclideanSpace.single u (1 : ℝ)) = b i u := fun i => by
      rw [EuclideanSpace.inner_single_right]; simp
    ext w
    have hw := congrArg (fun z : EuclideanSpace ℝ V => z w) hE
    simpa [hcoeff, Pi.single_apply, Finset.sum_apply, Pi.smul_apply] using hw
  have hcol : ((normAdjMatrix G) ^ k) v u = ((normAdjMatrix G) ^ k *ᵥ Pi.single u (1 : ℝ)) v := by
    simp [Matrix.mulVec_single]
  rw [hcol, hrepr, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, hmul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma sum_sq_eigenbasis_entry [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) :
    let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_normAdjMatrix G)
    let b := hT.eigenvectorBasis (finrank_euclideanSpace (𝕜 := ℝ) (ι := V))
    ∑ i : Fin (Fintype.card V), (b i v) ^ 2 = 1 := by
  intro hT b
  have hparseval := b.sum_sq_norm_inner_right (EuclideanSpace.single v (1 : ℝ))
  have hnorm : ‖EuclideanSpace.single v (1 : ℝ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp
  rw [hnorm] at hparseval
  have hcoeff : ∀ i : Fin (Fintype.card V),
      ‖inner ℝ (b i) (EuclideanSpace.single v (1 : ℝ))‖ ^ 2 = (b i v) ^ 2 := fun i => by
    rw [EuclideanSpace.inner_single_right]; simp [Real.norm_eq_abs, sq_abs]
  simp_rw [hcoeff] at hparseval
  exact hparseval

omit [Fintype V] in
private lemma bipart_sign_mul [DecidableEq V] {G : SimpleGraph V} {X Y : Finset V}
    (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V))
    (hdisj : Disjoint X Y) {v u : V} (hadj : G.Adj v u) :
    ((-1 : ℝ) ^ (if v ∈ X then 1 else 0)) * ((-1 : ℝ) ^ (if u ∈ X then 1 else 0)) = -1 := by
  rcases hbip.mem_of_adj hadj with ⟨hvX, huY⟩ | ⟨hvY, huX⟩
  · have hvX' : v ∈ X := hvX
    have huX' : u ∉ X := Finset.disjoint_right.mp hdisj huY
    simp [hvX', huX']
  · have hvX' : v ∉ X := Finset.disjoint_right.mp hdisj hvY
    have huX' : u ∈ X := huX
    simp [hvX', huX']

private lemma normAdjMatrix_bipart_spectral [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (h3 : 3 ≤ Fintype.card V)
    {X Y : Finset V} (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V))
    (hdisj : Disjoint X Y) :
    let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_normAdjMatrix G)
    let b := hT.eigenvectorBasis (finrank_euclideanSpace (𝕜 := ℝ) (ι := V))
    let lam := (isHermitian_normAdjMatrix G).eigenvalues₀
    let i0 : Fin (Fintype.card V) := ⟨0, by omega⟩
    let iLast : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
    lam i0 = 1 ∧
    lam iLast = -1 ∧
    (∀ v u : V, b i0 v * b i0 u =
      Real.sqrt (stationaryWeight G v) * Real.sqrt (stationaryWeight G u)) ∧
    (∀ v u : V, b iLast v * b iLast u =
      (-1 : ℝ) ^ ((if v ∈ X then 1 else 0) + (if u ∈ X then 1 else 0)) *
        (Real.sqrt (stationaryWeight G v) * Real.sqrt (stationaryWeight G u))) ∧
    0 ≤ eigenvalue2 G (by omega : 2 ≤ Fintype.card V) ∧
    (∀ i : Fin (Fintype.card V), i ≠ i0 → i ≠ iLast →
      |lam i| ≤ eigenvalue2 G (by omega : 2 ≤ Fintype.card V)) := by
  intro hT b lam i0 iLast
  have h2 : 2 ≤ Fintype.card V := by omega
  have hd : ∀ v : V, 0 < G.degree v := degree_pos_of_connected hconn h2
  have hm : 0 < G.edgeFinset.card := edgeFinset_card_pos_of_deg_pos (by omega) hd
  let s : V → ℝ := fun v => (-1 : ℝ) ^ (if v ∈ X then 1 else 0)
  have hs_sq : ∀ v : V, s v * s v = 1 := fun v => by dsimp [s]; split_ifs <;> norm_num
  have hanti : Antitone lam := (isHermitian_normAdjMatrix G).eigenvalues₀_antitone
  have hb_eig : ∀ i : Fin (Fintype.card V),
      normAdjMatrix G *ᵥ (b i : V → ℝ) = (lam i) • (b i : V → ℝ) :=
    normAdjMatrix_mulVec_eigenbasis G
  have hb_norm_sq : ∀ i : Fin (Fintype.card V), ∑ v : V, (b i v) ^ 2 = 1 := fun i => by
    have h1 : ‖b i‖ ^ 2 = 1 := by rw [b.orthonormal.1 i]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hS_norm_sq : ∀ x : V → ℝ, ∑ v : V, (s v * x v) ^ 2 = ∑ v : V, x v ^ 2 := fun x =>
    Finset.sum_congr rfl fun v _ => by
      calc (s v * x v) ^ 2 = (s v * s v) * x v ^ 2 := by ring
        _ = x v ^ 2 := by rw [hs_sq v, one_mul]
  have hS_anti : ∀ x : V → ℝ,
      normAdjMatrix G *ᵥ (fun v => s v * x v) =
        fun v => -(s v * (normAdjMatrix G *ᵥ x) v) := by
    intro x; ext v
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [normAdjMatrix_apply]
    split_ifs with hadj
    · have hsu := bipart_sign_mul hbip hdisj hadj
      calc (1 / Real.sqrt ((G.degree v : ℝ) * (G.degree u : ℝ))) * (s u * x u)
          = (s v * s v) * (1 / Real.sqrt ((G.degree v : ℝ) * (G.degree u : ℝ))) *
              (s u * x u) := by rw [hs_sq v, one_mul]
        _ = (s v * s u) *
              (s v * ((1 / Real.sqrt ((G.degree v : ℝ) * (G.degree u : ℝ))) * x u)) := by ring
        _ = -(s v * ((1 / Real.sqrt ((G.degree v : ℝ) * (G.degree u : ℝ))) * x u)) := by
            rw [hsu]; ring
    · simp
  have hS_ray : ∀ x : V → ℝ,
      ∑ v : V, (s v * x v) * (normAdjMatrix G *ᵥ (fun u => s u * x u)) v =
        -(∑ v : V, x v * (normAdjMatrix G *ᵥ x) v) := by
    intro x
    rw [hS_anti x, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    calc (s v * x v) * -(s v * (normAdjMatrix G *ᵥ x) v)
        = -((s v * s v) * (x v * (normAdjMatrix G *ᵥ x) v)) := by ring
      _ = -(x v * (normAdjMatrix G *ᵥ x) v) := by rw [hs_sq v, one_mul]
  have hrayleigh : ∀ x : V → ℝ,
      ∑ v : V, x v * (normAdjMatrix G *ᵥ x) v ≤ ∑ v : V, x v ^ 2 := fun x => by
    have hq := normAdjMatrix_quad_form G hd x
    have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ v : V, ∑ u : V,
        if G.Adj v u then
          (x v / Real.sqrt (G.degree v : ℝ) - x u / Real.sqrt (G.degree u : ℝ)) ^ 2
        else 0 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        split_ifs <;> positivity)
    linarith
  have hquad_bi : ∀ i : Fin (Fintype.card V),
      ∑ v : V, b i v * (normAdjMatrix G *ᵥ (b i : V → ℝ)) v = lam i := fun i => by
    rw [hb_eig i]
    calc ∑ v : V, b i v * ((lam i • (b i : V → ℝ)) v)
        = lam i * ∑ v : V, (b i v) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by simp; ring
      _ = lam i := by rw [hb_norm_sq i, mul_one]
  have hparseval : ∀ z : EuclideanSpace ℝ V,
      ∑ i : Fin (Fintype.card V), (inner ℝ (b i) z) ^ 2 = ∑ v : V, (z v) ^ 2 := fun z => by
    have hp := b.sum_sq_norm_inner_right z
    rw [EuclideanSpace.norm_sq_eq] at hp
    simpa [Real.norm_eq_abs, sq_abs] using hp
  have hrayleigh_expand : ∀ z : EuclideanSpace ℝ V,
      ∑ v : V, z v * (normAdjMatrix G *ᵥ (z : V → ℝ)) v =
        ∑ i : Fin (Fintype.card V), lam i * (inner ℝ (b i) z) ^ 2 := by
    intro z
    have h1 : ∑ v : V, z v * (normAdjMatrix G *ᵥ (z : V → ℝ)) v =
        inner ℝ z (Matrix.toEuclideanLin (normAdjMatrix G) z) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [Matrix.toLpLin_apply, dotProduct, mul_comm]
    rw [h1]
    conv_lhs => rw [← b.sum_repr' z]
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have heig : Matrix.toEuclideanLin (normAdjMatrix G) (b i) = (lam i) • b i :=
      hT.apply_eigenvectorBasis (finrank_euclideanSpace (𝕜 := ℝ) (ι := V)) i
    rw [sum_inner, Finset.sum_eq_single i]
    · rw [map_smul, heig, inner_smul_left, inner_smul_right, inner_smul_right]
      simp [b.orthonormal.1 i]; ring
    · intro j _ hji
      rw [map_smul, heig, inner_smul_left, inner_smul_right, inner_smul_right, b.orthonormal.2 hji]
      simp
    · intro h; exact absurd (Finset.mem_univ i) h
  let w1 : EuclideanSpace ℝ V := WithLp.toLp 2 (fun v => Real.sqrt (stationaryWeight G v))
  have hw1_norm : ∑ v : V, (w1 v) ^ 2 = 1 := by
    have hsq : ∀ v : V, (w1 v) ^ 2 = stationaryWeight G v := fun v => by
      change (Real.sqrt (stationaryWeight G v)) ^ 2 = stationaryWeight G v
      rw [stationaryWeight_def]
      exact Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (by positivity))
    simp_rw [hsq]
    exact (stationarySetWeight_def G Finset.univ).symm.trans (stationarySetWeight_univ G hm)
  have hlam0 : lam i0 = 1 := by
    apply le_antisymm
      (by have := hrayleigh (b i0 : V → ℝ); rw [hquad_bi i0, hb_norm_sq i0] at this; exact this)
    have h1 : ∑ v : V, w1 v * (normAdjMatrix G *ᵥ (w1 : V → ℝ)) v = 1 := by
      rw [normAdjMatrix_mulVec_stationarySqrt G hd]; simpa [sq] using hw1_norm
    rw [hrayleigh_expand w1] at h1
    have hle : ∑ i : Fin (Fintype.card V), lam i * (inner ℝ (b i) w1) ^ 2 ≤
        ∑ i : Fin (Fintype.card V), lam i0 * (inner ℝ (b i) w1) ^ 2 :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hanti (show i0 ≤ i from Nat.zero_le i.val)) (sq_nonneg _)
    rw [← Finset.mul_sum, hparseval w1, hw1_norm, mul_one] at hle
    linarith
  let wn : EuclideanSpace ℝ V := WithLp.toLp 2 (fun v => s v * w1 v)
  have hlamLast : lam iLast = -1 := by
    apply le_antisymm _ (by
      have := hrayleigh (fun v => s v * b iLast v)
      rw [hS_ray (b iLast : V → ℝ), hS_norm_sq (b iLast : V → ℝ), hquad_bi iLast, hb_norm_sq iLast]
        at this
      linarith)
    have h1 : ∑ v : V, wn v * (normAdjMatrix G *ᵥ (wn : V → ℝ)) v = -1 := by
      change ∑ v : V, (s v * w1 v) * (normAdjMatrix G *ᵥ (fun u => s u * w1 u)) v = -1
      rw [hS_ray (w1 : V → ℝ), normAdjMatrix_mulVec_stationarySqrt G hd]
      simpa [sq] using congrArg Neg.neg hw1_norm
    rw [hrayleigh_expand wn] at h1
    have hge : ∑ i : Fin (Fintype.card V), lam iLast * (inner ℝ (b i) wn) ^ 2 ≤
        ∑ i : Fin (Fintype.card V), lam i * (inner ℝ (b i) wn) ^ 2 :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hanti (by change i.val ≤ Fintype.card V - 1; omega))
          (sq_nonneg _)
    rw [← Finset.mul_sum, hparseval wn, show ∑ v : V, (wn v) ^ 2 = 1 from
      (hS_norm_sq (w1 : V → ℝ)).trans hw1_norm, mul_one] at hge
    linarith
  obtain ⟨c0, hc0⟩ := normAdjMatrix_eigenvector_one_eq_smul G hconn h2
    (by rw [hb_eig i0, hlam0, one_smul])
  have hc0_sq : c0 ^ 2 = 1 := by
    have h1 := hb_norm_sq i0
    have h2' : ∑ v : V, (b i0 v) ^ 2 = c0 ^ 2 * ∑ v : V, (w1 v) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by rw [hc0 v]; dsimp [w1]; ring
    rw [h2', hw1_norm, mul_one] at h1; exact h1
  have hb0_prod : ∀ v u : V, b i0 v * b i0 u =
      Real.sqrt (stationaryWeight G v) * Real.sqrt (stationaryWeight G u) := fun v u => by
    rw [hc0 v, hc0 u]
    calc (c0 * Real.sqrt (stationaryWeight G v)) * (c0 * Real.sqrt (stationaryWeight G u))
        = c0 ^ 2 * (Real.sqrt (stationaryWeight G v) * Real.sqrt (stationaryWeight G u)) := by ring
      _ = Real.sqrt (stationaryWeight G v) * Real.sqrt (stationaryWeight G u) := by
        rw [hc0_sq, one_mul]
  obtain ⟨cn, hcn⟩ := normAdjMatrix_eigenvector_one_eq_smul G hconn h2 (by
    rw [hS_anti (b iLast : V → ℝ), hb_eig iLast, hlamLast]; ext v; simp)
  have hbLast_eq : ∀ v : V, b iLast v = cn * (s v * Real.sqrt (stationaryWeight G v)) := fun v => by
    have hv := congrArg (s v * ·) (hcn v)
    calc b iLast v = (s v * s v) * b iLast v := by rw [hs_sq v, one_mul]
      _ = s v * (s v * b iLast v) := by ring
      _ = cn * (s v * Real.sqrt (stationaryWeight G v)) := by rw [hv]; ring
  have hcn_sq : cn ^ 2 = 1 := by
    have h1 := hb_norm_sq iLast
    have h2' : ∑ v : V, (b iLast v) ^ 2 = cn ^ 2 * ∑ v : V, (s v * w1 v) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by
        rw [hbLast_eq v]; dsimp [w1]; ring
    rw [h2', hS_norm_sq (w1 : V → ℝ), hw1_norm, mul_one] at h1; exact h1
  have hbLast_prod : ∀ v u : V, b iLast v * b iLast u =
      (-1 : ℝ) ^ ((if v ∈ X then 1 else 0) + (if u ∈ X then 1 else 0)) *
        (Real.sqrt (stationaryWeight G v) * Real.sqrt (stationaryWeight G u)) := fun v u => by
    rw [hbLast_eq v, hbLast_eq u, pow_add]
    calc (cn * (s v * Real.sqrt (stationaryWeight G v))) *
          (cn * (s u * Real.sqrt (stationaryWeight G u)))
        = cn ^ 2 * ((s v * s u) *
            (Real.sqrt (stationaryWeight G v) * Real.sqrt (stationaryWeight G u))) := by ring
      _ = (s v * s u) * (Real.sqrt (stationaryWeight G v) * Real.sqrt (stationaryWeight G u)) := by
        rw [hcn_sq, one_mul]
  have heig2_eq : eigenvalue2 G h2 = lam ⟨1, by omega⟩ := eigenvalue2_def G h2
  have hneg_le_lam1 : ∀ i : Fin (Fintype.card V), i ≠ iLast →
      -lam i ≤ eigenvalue2 G h2 := by
    intro i hi
    let Sbi : EuclideanSpace ℝ V := WithLp.toLp 2 (fun v => s v * b i v)
    have hSbi_orth : inner ℝ (b i0) Sbi = 0 := by
      have horth : ∑ v : V, b iLast v * b i v = 0 := by
        have h0 : inner ℝ (b iLast) (b i) = 0 := b.orthonormal.2 hi.symm
        rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
        simpa [dotProduct, mul_comm] using h0
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, Pi.star_apply]
      have hcn_ne : cn ≠ 0 := fun h => by rw [h] at hcn_sq; norm_num at hcn_sq
      have hsum : ∑ v : V, Sbi v * b i0 v = (c0 / cn) * ∑ v : V, b iLast v * b i v := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
        change (s v * b i v) * b i0 v = (c0 / cn) * (b iLast v * b i v)
        rw [hc0 v, hbLast_eq v]; field_simp [hcn_ne]
      rw [hsum, horth, mul_zero]
    have hray : ∑ v : V, Sbi v * (normAdjMatrix G *ᵥ (Sbi : V → ℝ)) v = -lam i := by
      change ∑ v : V, (s v * b i v) * (normAdjMatrix G *ᵥ (fun u => s u * b i u)) v = -lam i
      rw [hS_ray (b i : V → ℝ), hquad_bi i]
    rw [hrayleigh_expand Sbi] at hray
    have hle : ∑ j : Fin (Fintype.card V), lam j * (inner ℝ (b j) Sbi) ^ 2 ≤
        ∑ j : Fin (Fintype.card V), eigenvalue2 G h2 * (inner ℝ (b j) Sbi) ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : j = i0
      · subst hj; rw [hSbi_orth]; simp
      · have hj1 : (⟨1, by omega⟩ : Fin (Fintype.card V)) ≤ j := by
          change 1 ≤ j.val; have : j.val ≠ 0 := fun h0 => hj (Fin.ext h0); omega
        rw [heig2_eq]
        exact mul_le_mul_of_nonneg_right (hanti hj1) (sq_nonneg _)
    rw [← Finset.mul_sum, hparseval Sbi, show ∑ v : V, (Sbi v) ^ 2 = 1 from
      (hS_norm_sq (b i : V → ℝ)).trans (hb_norm_sq i), mul_one] at hle
    linarith
  have heig2_nonneg : 0 ≤ eigenvalue2 G h2 := by
    have h1_ne : (⟨1, by omega⟩ : Fin (Fintype.card V)) ≠ iLast := fun h => by
      have := congrArg Fin.val h; dsimp [iLast] at this; omega
    have h := hneg_le_lam1 ⟨1, by omega⟩ h1_ne
    linarith
  refine ⟨hlam0, hlamLast, hb0_prod, hbLast_prod, heig2_nonneg, fun i hi0 hiLast => ?_⟩
  rw [abs_le]
  refine ⟨by have := hneg_le_lam1 i hiLast; linarith, ?_⟩
  have hi1 : (⟨1, by omega⟩ : Fin (Fintype.card V)) ≤ i := by
    change 1 ≤ i.val; have : i.val ≠ 0 := fun h0 => hi0 (Fin.ext h0); omega
  rw [heig2_eq]
  exact hanti hi1

end SpectralHelpers

section MainResults

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lemma 2.7** (Lemma 5.2 in Jiang–Letzter–Methuku–Yepremyan, `main.tex:191-200`):
for a connected bipartite graph `G` on `n ≥ 3` vertices with bipartition `{X, Y}` and `m` edges,
the `k`-step random walk transition probabilities satisfy
`|(M^k)_{v, u} - (d(u) / (2m)) (1 + (-1)^{k + 1_{v ∈ X} + 1_{u ∈ X}})| ≤ √(d(u)/d(v)) λ₂(N)^k`. -/
theorem lemma_markovchain (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (h3 : 3 ≤ Fintype.card V)
    {X Y : Finset V} (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V))
    (hdisj : Disjoint X Y) (_hcov : X ∪ Y = Finset.univ)
    {k : ℕ} (_hk : 1 ≤ k) (v u : V) :
    |((walkMatrix G) ^ k) v u -
      ((G.degree u : ℝ) / (2 * (G.edgeFinset.card : ℝ))) *
        (1 + (-1 : ℝ) ^ (k + (if v ∈ X then 1 else 0) + (if u ∈ X then 1 else 0)))| ≤
      Real.sqrt ((G.degree u : ℝ) / (G.degree v : ℝ)) *
        (eigenvalue2 G (by omega : 2 ≤ Fintype.card V)) ^ k := by
  have h2 : 2 ≤ Fintype.card V := by omega
  have hd : ∀ x : V, 0 < G.degree x := degree_pos_of_connected hconn h2
  have hm : (0 : ℝ) < 2 * (G.edgeFinset.card : ℝ) := by
    have := edgeFinset_card_pos_of_deg_pos (by omega) hd; positivity
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_normAdjMatrix G)
  let b := hT.eigenvectorBasis (finrank_euclideanSpace (𝕜 := ℝ) (ι := V))
  let lam := (isHermitian_normAdjMatrix G).eigenvalues₀
  let i0 : Fin (Fintype.card V) := ⟨0, by omega⟩
  let iLast : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
  obtain ⟨hlam0, hlamLast, hb0_prod, hbLast_prod, heig2_nn, hlam_abs⟩ :=
    normAdjMatrix_bipart_spectral G hconn h3 hbip hdisj
  have hi0_ne : i0 ≠ iLast := fun h => by
    have := congrArg Fin.val h; dsimp [i0, iLast] at this; omega
  let S : Finset (Fin (Fintype.card V)) := (Finset.univ.erase i0).erase iLast
  have hsum_split :
      ((normAdjMatrix G) ^ k) v u =
        lam i0 ^ k * b i0 v * b i0 u + lam iLast ^ k * b iLast v * b iLast u +
          ∑ i ∈ S, lam i ^ k * b i v * b i u := by
    rw [normAdjMatrix_pow_entry_eq_sum_eigenbasis G k v u]
    have h1 := Finset.add_sum_erase Finset.univ (fun i => lam i ^ k * b i v * b i u)
      (Finset.mem_univ i0)
    have h2' := Finset.add_sum_erase (Finset.univ.erase i0) (fun i => lam i ^ k * b i v * b i u)
      (Finset.mem_erase.mpr ⟨hi0_ne.symm, Finset.mem_univ iLast⟩)
    linarith
  have hmain_terms :
      (Real.sqrt (G.degree u : ℝ) / Real.sqrt (G.degree v : ℝ)) *
        (lam i0 ^ k * b i0 v * b i0 u + lam iLast ^ k * b iLast v * b iLast u) =
        ((G.degree u : ℝ) / (2 * (G.edgeFinset.card : ℝ))) *
          (1 + (-1 : ℝ) ^ (k + (if v ∈ X then 1 else 0) + (if u ∈ X then 1 else 0))) := by
    rw [show lam i0 = 1 from hlam0, one_pow, one_mul, show lam iLast = -1 from hlamLast]
    have hp0 : b i0 v * b i0 u =
        Real.sqrt (stationaryWeight G v) * Real.sqrt (stationaryWeight G u) := hb0_prod v u
    have hpn : (-1 : ℝ) ^ k * b iLast v * b iLast u =
        (-1 : ℝ) ^ (k + (if v ∈ X then 1 else 0) + (if u ∈ X then 1 else 0)) *
          (Real.sqrt (stationaryWeight G v) * Real.sqrt (stationaryWeight G u)) := by
      rw [mul_assoc, show b iLast v * b iLast u = _ from hbLast_prod v u,
        ← mul_assoc, ← pow_add, add_assoc]
    rw [hp0, hpn]
    have hdv : (0 : ℝ) < (G.degree v : ℝ) := Nat.cast_pos.mpr (hd v)
    have hdu : (0 : ℝ) < (G.degree u : ℝ) := Nat.cast_pos.mpr (hd u)
    have hprod :
        (Real.sqrt (G.degree u : ℝ) / Real.sqrt (G.degree v : ℝ)) *
          (Real.sqrt (stationaryWeight G v) * Real.sqrt (stationaryWeight G u)) =
          (G.degree u : ℝ) / (2 * (G.edgeFinset.card : ℝ)) := by
      rw [stationaryWeight_def, stationaryWeight_def, Real.sqrt_div hdv.le, Real.sqrt_div hdu.le]
      have hsv : Real.sqrt (G.degree v : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hdv).ne'
      have hsm : Real.sqrt (2 * (G.edgeFinset.card : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
      have hm1 : (G.edgeFinset.card : ℝ) ≠ 0 := by linarith
      field_simp [hsv, hsm, hm1]
      rw [Real.sq_sqrt hdu.le, Real.sq_sqrt hm.le]
      ring
    calc (Real.sqrt (G.degree u : ℝ) / Real.sqrt (G.degree v : ℝ)) *
          (Real.sqrt (stationaryWeight G v) * Real.sqrt (stationaryWeight G u) +
            (-1 : ℝ) ^ (k + (if v ∈ X then 1 else 0) + (if u ∈ X then 1 else 0)) *
              (Real.sqrt (stationaryWeight G v) * Real.sqrt (stationaryWeight G u)))
        = ((Real.sqrt (G.degree u : ℝ) / Real.sqrt (G.degree v : ℝ)) *
            (Real.sqrt (stationaryWeight G v) * Real.sqrt (stationaryWeight G u))) *
            (1 + (-1 : ℝ) ^ (k + (if v ∈ X then 1 else 0) + (if u ∈ X then 1 else 0))) := by ring
      _ = ((G.degree u : ℝ) / (2 * (G.edgeFinset.card : ℝ))) *
            (1 + (-1 : ℝ) ^ (k + (if v ∈ X then 1 else 0) + (if u ∈ X then 1 else 0))) := by
        rw [hprod]
  have hdiff :
      ((walkMatrix G) ^ k) v u -
        ((G.degree u : ℝ) / (2 * (G.edgeFinset.card : ℝ))) *
          (1 + (-1 : ℝ) ^ (k + (if v ∈ X then 1 else 0) + (if u ∈ X then 1 else 0))) =
        (Real.sqrt (G.degree u : ℝ) / Real.sqrt (G.degree v : ℝ)) *
          ∑ i ∈ S, lam i ^ k * b i v * b i u := by
    rw [walkMatrix_pow_eq_normAdjMatrix_pow G hd k v u, hsum_split, mul_add, hmain_terms]; ring
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity :
      0 ≤ Real.sqrt (G.degree u : ℝ) / Real.sqrt (G.degree v : ℝ)),
    ← Real.sqrt_div (Nat.cast_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  have hsum_le :
      |∑ i ∈ S, lam i ^ k * b i v * b i u| ≤
        (eigenvalue2 G h2) ^ k * ∑ i ∈ S, |b i v| * |b i u| := by
    calc |∑ i ∈ S, lam i ^ k * b i v * b i u|
        ≤ ∑ i ∈ S, |lam i ^ k * b i v * b i u| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ S, |lam i| ^ k * (|b i v| * |b i u|) :=
          Finset.sum_congr rfl fun _ _ => by rw [abs_mul, abs_mul, abs_pow, mul_assoc]
      _ ≤ ∑ i ∈ S, (eigenvalue2 G h2) ^ k * (|b i v| * |b i u|) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hiLast : i ≠ iLast := (Finset.mem_erase.mp hi).1
          have hi0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (abs_nonneg _) (hlam_abs i hi0 hiLast) k) (by positivity)
      _ = (eigenvalue2 G h2) ^ k * ∑ i ∈ S, |b i v| * |b i u| := (Finset.mul_sum _ _ _).symm
  have hamgm : ∑ i ∈ S, |b i v| * |b i u| ≤ 1 := by
    have hpt : ∑ i ∈ S, |b i v| * |b i u| ≤
        (1 / 2 : ℝ) * (∑ i ∈ S, (b i v) ^ 2 + ∑ i ∈ S, (b i u) ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hsq : 0 ≤ (|b i v| - |b i u|) ^ 2 := sq_nonneg _
      have := sq_abs (b i v); have := sq_abs (b i u)
      nlinarith
    have hv_le : ∑ i ∈ S, (b i v) ^ 2 ≤ 1 :=
      (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans_eq (sum_sq_eigenbasis_entry G v)
    have hu_le : ∑ i ∈ S, (b i u) ^ 2 ≤ 1 :=
      (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans_eq (sum_sq_eigenbasis_entry G u)
    linarith
  exact hsum_le.trans ((mul_le_mul_of_nonneg_left hamgm (pow_nonneg heig2_nn k)).trans_eq
    (mul_one _))

/-- **Theorem 2.9** (Theorem 5.3 in Lovász 1993, `main.tex:216-219`):
for any graph `G` on `n ≥ 2` vertices without isolated vertices,
`λ₂(N(G)) ≤ 1 - Φ_G² / 8`. Proved by bridging to the reversible-Markov-chain Cheeger inequality
`ProbabilityTheory.Kernel.IsReversible.half_sq_bottleneckRatio_le_spectralGap`. -/
theorem thm_lovasz_cheeger (G : SimpleGraph V) [DecidableRel G.Adj]
    (h2 : 2 ≤ Fintype.card V) (hd : ∀ v : V, 0 < G.degree v) :
    eigenvalue2 G h2 ≤ 1 - (conductance G) ^ 2 / 8 := by
  classical
  let _ : MeasurableSpace V := ⊤
  have _ : MeasurableSingletonClass V := ⟨fun _ => trivial⟩
  have hdeg_vc : ∀ x : V, vertexConductance G.unitConductance x = (G.degree x : ℝ) := fun x => by
    rw [G.vertexConductance_unitConductance x, ← SimpleGraph.card_neighborFinset_eq_degree,
      ← Set.ncard_coe_finset, G.coe_neighborFinset]
  have htot : totalConductance G.unitConductance = 2 * (G.edgeFinset.card : ℝ) := by
    rw [G.totalConductance_unitConductance, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  have hm : 0 < G.edgeFinset.card := edgeFinset_card_pos_of_deg_pos (by omega) hd
  have hmR : (0 : ℝ) < 2 * (G.edgeFinset.card : ℝ) := by positivity
  have htot_pos : 0 < totalConductance G.unitConductance := by rw [htot]; exact hmR
  let κ : Kernel V V := G.randomWalkKernel
  let π : Measure V :=
    (ENNReal.ofReal (totalConductance G.unitConductance))⁻¹ • conductanceMeasure G.unitConductance
  have _ : IsMarkovKernel κ := G.instIsMarkovKernelRandomWalkKernel
  have _ : IsProbabilityMeasure π :=
    isProbabilityMeasure_inv_totalConductance_smul_conductanceMeasure htot_pos
  have hrev : κ.IsReversible π := by
    rw [Kernel.isReversible_iff_singleton]
    intro x y
    have h0 := (Kernel.isReversible_iff_singleton.mp
      (isReversible_conductanceKernel G.isConductanceNetwork_unitConductance)) x y
    simp only [κ, π, SimpleGraph.randomWalkKernel_def, smul_apply, smul_eq_mul, mul_assoc]
    rw [h0]
  have hpi_sing : ∀ x : V, π.real {x} = stationaryWeight G x := fun x => by
    simp only [π, Measure.real, smul_apply, smul_eq_mul, conductanceMeasure_singleton,
      hdeg_vc x, htot, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hmR.le, ENNReal.toReal_ofReal (Nat.cast_nonneg _),
      stationaryWeight_def, div_eq_inv_mul]
  have hpi_finset : ∀ S : Finset V, π.real (S : Set V) = stationarySetWeight G S := fun S => by
    have hU : (S : Set V) = ⋃ x ∈ S, ({x} : Set V) := by ext x; simp
    rw [Measure.real, hU,
      measure_biUnion_finset (fun x _ y _ hxy => Set.disjoint_singleton.mpr hxy)
        (fun _ _ => measurableSet_singleton _),
      ENNReal.toReal_sum (fun x _ => measure_ne_top π {x}), stationarySetWeight_def]
    refine Finset.sum_congr rfl fun x _ => by rw [← hpi_sing x, Measure.real]
  have hpi_compl_sum : ∀ S : Finset V,
      stationarySetWeight G S + stationarySetWeight G Sᶜ = 1 := fun S => by
    rw [stationarySetWeight_def, stationarySetWeight_def, Finset.sum_add_sum_compl,
      ← stationarySetWeight_def, stationarySetWeight_univ G hm]
  have hkap_sing : ∀ x y : V, (κ x).real {y} = walkMatrix G x y := fun x y => by
    have hvc_pos : 0 < vertexConductance G.unitConductance x := by
      rw [hdeg_vc x]; exact Nat.cast_pos.mpr (hd x)
    simp only [κ, SimpleGraph.randomWalkKernel_def,
      conductanceKernel_real_singleton_of_pos hvc_pos y, hdeg_vc x, walkMatrix_apply]
    by_cases hadj : G.Adj x y <;> simp [hadj]
  have hedgeFlow : ∀ S : Finset V,
      κ.edgeFlow π (S : Set V) (S : Set V)ᶜ =
        (edgeCut G S Sᶜ : ℝ) / (2 * (G.edgeFinset.card : ℝ)) := by
    intro S
    rw [Kernel.edgeFlow_def, edgeCut_def, Finset.card_filter, Finset.sum_product,
      Nat.cast_sum, Finset.sum_div]
    have hterm : ∀ x y : V,
        π.real {x} * (κ x).real {y} =
          if G.Adj x y then 1 / (2 * (G.edgeFinset.card : ℝ)) else 0 := fun x y => by
      rw [hpi_sing x, hkap_sing x y, stationaryWeight_def, walkMatrix_apply]
      split_ifs with hadj
      · have hdx : (G.degree x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hd x).ne'
        field_simp [hdx]
      · simp
    calc ∑ x : V, ∑ y : V, (S : Set V).indicator
          (fun x => (S : Set V)ᶜ.indicator (fun y => π.real {x} * (κ x).real {y}) y) x
        = ∑ x ∈ S, ∑ y ∈ Sᶜ, π.real {x} * (κ x).real {y} := by
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          · refine Finset.sum_congr rfl fun x hx => ?_
            simp_rw [Set.indicator_of_mem (Finset.mem_coe.mpr hx)]
            rw [← Finset.sum_subset (Finset.subset_univ Sᶜ)]
            · refine Finset.sum_congr rfl fun y hy => ?_
              rw [Set.indicator_of_mem (by simpa using hy)]
            · intro y _ hy
              rw [Set.indicator_of_notMem (by simpa using hy)]
          · intro x _ hx
            refine Finset.sum_eq_zero fun y _ => ?_
            rw [Set.indicator_of_notMem (by simpa using hx)]
      _ = ∑ x ∈ S, (∑ y ∈ Sᶜ, if G.Adj x y then (1 : ℕ) else 0 : ℕ) /
            (2 * (G.edgeFinset.card : ℝ)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Nat.cast_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun y _ => by rw [hterm x y]; split_ifs <;> simp
  have hcut_ne : {A : Set V | 0 < π.real A ∧ π.real A ≤ 1 / 2}.Nonempty := by
    obtain ⟨u, w, huw⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
    have hdu : (0 : ℝ) < (G.degree u : ℝ) := Nat.cast_pos.mpr (hd u)
    have hdw : (0 : ℝ) < (G.degree w : ℝ) := Nat.cast_pos.mpr (hd w)
    have hu_pos : 0 < π.real (({u} : Finset V) : Set V) := by
      rw [hpi_finset, stationarySetWeight_def, Finset.sum_singleton, stationaryWeight_def]
      positivity
    have huc_pos : 0 < π.real (({u}ᶜ : Finset V) : Set V) := by
      rw [hpi_finset, stationarySetWeight_def]
      simp_rw [stationaryWeight_def]
      exact Finset.sum_pos' (fun _ _ => div_nonneg (Nat.cast_nonneg _) hmR.le)
        ⟨w, Finset.mem_compl.mpr (Finset.notMem_singleton.mpr huw.symm), div_pos hdw hmR⟩
    have hsum : π.real (({u} : Finset V) : Set V) + π.real (({u}ᶜ : Finset V) : Set V) = 1 := by
      rw [hpi_finset, hpi_finset]; exact hpi_compl_sum {u}
    rcases le_total (π.real (({u} : Finset V) : Set V)) (π.real (({u}ᶜ : Finset V) : Set V)) with
      hle | hle
    · exact ⟨({u} : Finset V), hu_pos, by linarith⟩
    · exact ⟨({u}ᶜ : Finset V), huc_pos, by linarith⟩
  have hcond_nn : 0 ≤ conductance G :=
    le_conductance G h2 fun S _ _ => by
      rw [setConductance_def]
      exact div_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (mul_nonneg hmR.le (stationarySetWeight_nonneg G S))
          (stationarySetWeight_nonneg G Sᶜ))
  have hcond_le_bot : conductance G / 2 ≤ κ.bottleneckRatio π := by
    obtain ⟨A, ⟨hA0, hA1⟩, hAeq⟩ :=
      Kernel.exists_mem_conductanceRatio_eq_bottleneckRatio κ π hcut_ne
    let S : Finset V := A.toFinset
    have hSA : (S : Set V) = A := Set.coe_toFinset A
    have hS_ne : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have : π.real A = 0 := by rw [← hSA, h, Finset.coe_empty, measureReal_empty]
      linarith
    have hSc_ne : Sᶜ.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have hSuniv : S = Finset.univ := by
        ext x; simp only [Finset.mem_univ, iff_true]
        by_contra hx; exact Finset.notMem_empty x (h ▸ Finset.mem_compl.mpr hx)
      have : π.real A = 1 := by
        rw [← hSA, hSuniv, hpi_finset, stationarySetWeight_univ G hm]
      linarith
    have hpiS : π.real A = stationarySetWeight G S := by rw [← hSA, hpi_finset S]
    have hSc_half : (1 / 2 : ℝ) ≤ stationarySetWeight G Sᶜ := by
      have := hpi_compl_sum S; linarith
    have hSc_pos : 0 < stationarySetWeight G Sᶜ := by linarith
    have hratio : κ.conductanceRatio π A = stationarySetWeight G Sᶜ * setConductance G S := by
      rw [Kernel.conductanceRatio_def, ← hSA, hedgeFlow S, hpi_finset S, setConductance_def]
      field_simp [hSc_pos.ne']
    rw [← hAeq, hratio]
    calc conductance G / 2 = (1 / 2) * conductance G := by ring
      _ ≤ stationarySetWeight G Sᶜ * conductance G :=
          mul_le_mul_of_nonneg_right hSc_half hcond_nn
      _ ≤ stationarySetWeight G Sᶜ * setConductance G S :=
          mul_le_mul_of_nonneg_left (conductance_le_setConductance G hS_ne hSc_ne) hSc_pos.le
  have hgap_le : κ.spectralGap π ≤ 1 - eigenvalue2 G h2 := by
    let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_normAdjMatrix G)
    let b := hT.eigenvectorBasis (finrank_euclideanSpace (𝕜 := ℝ) (ι := V))
    let lam := (isHermitian_normAdjMatrix G).eigenvalues₀
    let i0 : Fin (Fintype.card V) := ⟨0, by omega⟩
    let i1 : Fin (Fintype.card V) := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; norm_num [i0, i1] at this
    have heig2_eq : eigenvalue2 G h2 = lam i1 := eigenvalue2_def G h2
    let w1 : EuclideanSpace ℝ V := WithLp.toLp 2 (fun v => Real.sqrt (stationaryWeight G v))
    let c0 : ℝ := inner ℝ w1 (b i0)
    let c1 : ℝ := inner ℝ w1 (b i1)
    have hb_eig : ∀ i : Fin (Fintype.card V),
        normAdjMatrix G *ᵥ (b i : V → ℝ) = (lam i) • (b i : V → ℝ) :=
      normAdjMatrix_mulVec_eigenbasis G
    have hdot_b : ∀ i j : Fin (Fintype.card V),
        ∑ v : V, b i v * b j v = if i = j then 1 else 0 := fun i j => by
      by_cases hij : i = j
      · subst hij
        have h1 : ‖b i‖ ^ 2 = 1 := by rw [b.orthonormal.1 i]; norm_num
        rw [EuclideanSpace.norm_sq_eq] at h1
        simpa [Real.norm_eq_abs, sq_abs, sq] using h1
      · have h0 : inner ℝ (b i) (b j) = 0 := b.orthonormal.2 hij
        rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
        simpa [dotProduct, hij, mul_comm] using h0
    have hinner_w : ∀ i : Fin (Fintype.card V),
        ∑ v : V, Real.sqrt (stationaryWeight G v) * b i v = inner ℝ w1 (b i) := fun i => by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, w1, mul_comm]
    have hx_ex : ∃ x : V → ℝ,
        (∑ v : V, Real.sqrt (stationaryWeight G v) * x v = 0) ∧
        (0 < ∑ v : V, x v ^ 2) ∧
        eigenvalue2 G h2 * (∑ v : V, x v ^ 2) ≤ ∑ v : V, x v * (normAdjMatrix G *ᵥ x) v := by
      by_cases hc1 : c1 = 0
      · refine ⟨(b i1 : V → ℝ), by rw [hinner_w i1]; exact hc1, ?_, ?_⟩
        · have h1 := hdot_b i1 i1; simp only [↓reduceIte] at h1; simp_rw [sq]; linarith
        · rw [hb_eig i1, heig2_eq]
          have : ∑ v : V, b i1 v * ((lam i1 • (b i1 : V → ℝ)) v) =
              lam i1 * ∑ v : V, b i1 v ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by simp; ring
          rw [this]
      · let x : V → ℝ := fun v => c1 * b i0 v - c0 * b i1 v
        have hnorm_x : ∑ v : V, x v ^ 2 = c1 ^ 2 + c0 ^ 2 := by
          have hexp : ∑ v : V, x v ^ 2 =
              c1 ^ 2 * (∑ v : V, b i0 v * b i0 v) -
              2 * c1 * c0 * (∑ v : V, b i0 v * b i1 v) +
              c0 ^ 2 * (∑ v : V, b i1 v * b i1 v) := by
            simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ => by dsimp [x]; ring
          rw [hexp, hdot_b i0 i0, hdot_b i0 i1, hdot_b i1 i1]; simp [hi01]
        have hNx : normAdjMatrix G *ᵥ x =
            fun v => c1 * lam i0 * b i0 v - c0 * lam i1 * b i1 v := by
          have hx_eq : x = c1 • (b i0 : V → ℝ) - c0 • (b i1 : V → ℝ) := by ext v; simp [x]
          rw [hx_eq, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
            hb_eig i0, hb_eig i1]
          ext v; simp [Pi.smul_apply]; ring
        have hquad_x : ∑ v : V, x v * (normAdjMatrix G *ᵥ x) v =
            c1 ^ 2 * lam i0 + c0 ^ 2 * lam i1 := by
          rw [hNx]
          have hexp : ∑ v : V, x v * (c1 * lam i0 * b i0 v - c0 * lam i1 * b i1 v) =
              c1 ^ 2 * lam i0 * (∑ v : V, b i0 v * b i0 v) -
              c1 * c0 * (lam i0 + lam i1) * (∑ v : V, b i0 v * b i1 v) +
              c0 ^ 2 * lam i1 * (∑ v : V, b i1 v * b i1 v) := by
            simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ => by dsimp [x]; ring
          rw [hexp, hdot_b i0 i0, hdot_b i0 i1, hdot_b i1 i1]; simp [hi01]
        refine ⟨x, ?_, by rw [hnorm_x]; positivity, ?_⟩
        · have : ∑ v : V, Real.sqrt (stationaryWeight G v) * x v =
              c1 * (∑ v : V, Real.sqrt (stationaryWeight G v) * b i0 v) -
              c0 * (∑ v : V, Real.sqrt (stationaryWeight G v) * b i1 v) := by
            simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun v _ => by dsimp [x]; ring
          rw [this, hinner_w i0, hinner_w i1]; dsimp [c0, c1]; ring
        · rw [hnorm_x, hquad_x, heig2_eq]
          have hanti : lam i1 ≤ lam i0 :=
            (isHermitian_normAdjMatrix G).eigenvalues₀_antitone (show i0 ≤ i1 from Nat.zero_le 1)
          nlinarith [sq_nonneg c1]
    obtain ⟨x, hx_orth, hx_pos, hx_ray⟩ := hx_ex
    let f : V → ℝ := fun v => x v / Real.sqrt (stationaryWeight G v)
    have hsw_pos : ∀ v : V, 0 < stationaryWeight G v := fun v => by
      rw [stationaryWeight_def]; have := hd v; positivity
    have hmean : Kernel.stationaryMean π f = 0 := by
      rw [Kernel.stationaryMean_def]
      calc ∑ v : V, π.real {v} * f v
          = ∑ v : V, Real.sqrt (stationaryWeight G v) * x v := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [hpi_sing v]; dsimp [f]
            have hs : Real.sqrt (stationaryWeight G v) ≠ 0 :=
              (Real.sqrt_pos.mpr (hsw_pos v)).ne'
            field_simp [hs]; rw [Real.sq_sqrt (hsw_pos v).le]; ring
        _ = 0 := hx_orth
    have hvar : Kernel.stationaryVar π f = ∑ v : V, x v ^ 2 := by
      rw [Kernel.stationaryVar_def, hmean]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [hpi_sing v, sub_zero]; dsimp [f]
      rw [div_pow, Real.sq_sqrt (hsw_pos v).le]
      field_simp [(hsw_pos v).ne']
    have henergy : κ.dirichletEnergy π f =
        (∑ v : V, x v ^ 2) - ∑ v : V, x v * (normAdjMatrix G *ᵥ x) v := by
      rw [Kernel.dirichletEnergy_def, Kernel.dirichletForm_def, Kernel.stationaryInner_def]
      simp_rw [Kernel.markovStepOp_eq_sum, hpi_sing, hkap_sing]
      have h1 :
          ∑ v : V, stationaryWeight G v * (f v - ∑ u : V, walkMatrix G v u * f u) * f v =
            (∑ v : V, stationaryWeight G v * f v ^ 2) -
              ∑ v : V, ∑ u : V, stationaryWeight G v * walkMatrix G v u * f u * f v := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun u _ => by ring
      rw [h1]
      congr 1
      · refine Finset.sum_congr rfl fun v _ => ?_
        dsimp [f]; rw [div_pow, Real.sq_sqrt (hsw_pos v).le]
        field_simp [(hsw_pos v).ne']
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [walkMatrix_apply, normAdjMatrix_apply]
        split_ifs with hadj
        · dsimp [f]
          have hdv : (0 : ℝ) < (G.degree v : ℝ) := Nat.cast_pos.mpr (hd v)
          have hdu : (0 : ℝ) < (G.degree u : ℝ) := Nat.cast_pos.mpr (hd u)
          rw [stationaryWeight_def, stationaryWeight_def, Real.sqrt_div hdv.le,
            Real.sqrt_div hdu.le, Real.sqrt_mul hdv.le]
          have hsv : Real.sqrt (G.degree v : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hdv).ne'
          have hsu : Real.sqrt (G.degree u : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hdu).ne'
          have hsm : Real.sqrt (2 * (G.edgeFinset.card : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hmR).ne'
          field_simp [hdv.ne', hmR.ne', hsv, hsu, hsm]
          rw [Real.sq_sqrt hmR.le]; ring
        · simp
    have hpoin := (Kernel.isPoincareConstant_iff κ π (κ.spectralGap π)).mp
      hrev.invariant.isPoincareConstant_spectralGap f
    rw [hvar, henergy] at hpoin
    exact le_of_mul_le_mul_right (by linarith) hx_pos
  have hcheeger := hrev.half_sq_bottleneckRatio_le_spectralGap
  have hsq : (conductance G) ^ 2 / 8 ≤ κ.bottleneckRatio π ^ 2 / 2 := by
    have h1 : (conductance G / 2) ^ 2 ≤ κ.bottleneckRatio π ^ 2 :=
      pow_le_pow_left₀ (by linarith) hcond_le_bot 2
    linarith
  linarith

/-- **Lemma 2.10** (`main.tex:221-239`): every `K`-almost-regular `λ`-expander (`λ > 0`, `K ≥ 1`)
without isolated vertices satisfies `Φ_G ≥ λ / K`. -/
theorem lemma_boundingconductance (G : SimpleGraph V) [DecidableRel G.Adj] {lam K : ℝ}
    (hlam : 0 < lam) (hK : 1 ≤ K) (h2 : 2 ≤ Fintype.card V)
    (hd : ∀ v : V, 0 < G.degree v)
    (hreg : IsKAlmostRegular G K) (hexp : IsExpander G lam) :
    lam / K ≤ conductance G := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hm : 0 < G.edgeFinset.card := edgeFinset_card_pos_of_deg_pos (by omega) hd
  have hmR : (0 : ℝ) < 2 * (G.edgeFinset.card : ℝ) := by positivity
  obtain ⟨v₀, hv₀⟩ := G.exists_minimal_degree_vertex
  have hmin_pos : (0 : ℝ) < (G.minDegree : ℝ) := by
    rw [hv₀]; exact Nat.cast_pos.mpr (hd v₀)
  have hhalf_case : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty →
      (S.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 → lam / K ≤ setConductance G S := by
    intro S hS hSc hhalf
    rw [setConductance_def]
    have hcut_lb : lam * (G.minDegree : ℝ) * (S.card : ℝ) ≤ (edgeCut G S Sᶜ : ℝ) := by
      have h1 := (isExpander_iff G lam).mp hexp S hhalf
      have h2' := minDegree_le_avgDegree G
      have hS_nn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hpiS_pos : 0 < stationarySetWeight G S := by
      rw [stationarySetWeight_def]; simp_rw [stationaryWeight_def]
      obtain ⟨v, hv⟩ := hS
      exact Finset.sum_pos' (fun _ _ => div_nonneg (Nat.cast_nonneg _) hmR.le)
        ⟨v, hv, div_pos (Nat.cast_pos.mpr (hd v)) hmR⟩
    have hpiSc_pos : 0 < stationarySetWeight G Sᶜ := by
      rw [stationarySetWeight_def]; simp_rw [stationaryWeight_def]
      obtain ⟨v, hv⟩ := hSc
      exact Finset.sum_pos' (fun _ _ => div_nonneg (Nat.cast_nonneg _) hmR.le)
        ⟨v, hv, div_pos (Nat.cast_pos.mpr (hd v)) hmR⟩
    have hpiSc_le : stationarySetWeight G Sᶜ ≤ 1 := stationarySetWeight_le_one G hm Sᶜ
    have h2m_piS : 2 * (G.edgeFinset.card : ℝ) * stationarySetWeight G S =
        ∑ v ∈ S, (G.degree v : ℝ) := by
      rw [stationarySetWeight_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by rw [stationaryWeight_def]; field_simp [hmR.ne']
    have hdeg_ub : ∑ v ∈ S, (G.degree v : ℝ) ≤ K * (G.minDegree : ℝ) * (S.card : ℝ) := by
      calc ∑ v ∈ S, (G.degree v : ℝ)
          ≤ ∑ _v ∈ S, (G.maxDegree : ℝ) :=
            Finset.sum_le_sum fun v _ => by exact_mod_cast G.degree_le_maxDegree v
        _ = (S.card : ℝ) * (G.maxDegree : ℝ) := by simp
        _ ≤ (S.card : ℝ) * (K * (G.minDegree : ℝ)) :=
            mul_le_mul_of_nonneg_left ((isKAlmostRegular_iff G K).mp hreg) (Nat.cast_nonneg _)
        _ = K * (G.minDegree : ℝ) * (S.card : ℝ) := by ring
    have hden_pos :
        0 < 2 * (G.edgeFinset.card : ℝ) * stationarySetWeight G S * stationarySetWeight G Sᶜ :=
      mul_pos (mul_pos hmR hpiS_pos) hpiSc_pos
    have hden_ub :
        2 * (G.edgeFinset.card : ℝ) * stationarySetWeight G S * stationarySetWeight G Sᶜ ≤
          K * (G.minDegree : ℝ) * (S.card : ℝ) :=
      (mul_le_mul_of_nonneg_left hpiSc_le (mul_nonneg hmR.le hpiS_pos.le)).trans
        (by rw [mul_one, h2m_piS]; exact hdeg_ub)
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    rw [div_le_div_iff₀ (by linarith) hden_pos]
    nlinarith
  refine le_conductance G h2 fun S hS hSc => ?_
  have hsum : (S.card : ℝ) + (Sᶜ.card : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast Finset.card_add_card_compl S
  rcases le_total (S.card : ℝ) (Sᶜ.card : ℝ) with hle | hle
  · exact hhalf_case S hS hSc (by linarith)
  · rw [← setConductance_compl G S]
    exact hhalf_case Sᶜ hSc (by rwa [compl_compl]) (by linarith)

private lemma isExpander_le_one {G : SimpleGraph V} [DecidableRel G.Adj] {lam : ℝ}
    (h2 : 2 ≤ Fintype.card V) (hd : ∀ v : V, 0 < G.degree v)
    (hexp : IsExpander G lam) : lam ≤ 1 := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀, hv₀⟩ := G.exists_minimal_degree_vertex
  have hcard : (({v₀} : Finset V).card : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h2
    simp; linarith
  have hexp1 := (isExpander_iff G lam).mp hexp {v₀} hcard
  have hcut : edgeCut G {v₀} {v₀}ᶜ = G.degree v₀ := by
    rw [edgeCut_eq_sum_card_filter, Finset.sum_singleton,
      ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext u
    simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_singleton,
      SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => h.2, fun h => ⟨(G.ne_of_adj h).symm, h⟩⟩
  rw [hcut, Finset.card_singleton, Nat.cast_one, mul_one, ← hv₀] at hexp1
  have havg_pos : 0 < avgDegree G := avgDegree_pos_of_deg_pos (by omega) hd
  have hmin_le : (G.minDegree : ℝ) ≤ avgDegree G := minDegree_le_avgDegree G
  nlinarith

/-- **Corollary 2.11** (`main.tex:243-251`): for a bipartite `K`-almost-regular `λ`-expander
without isolated vertices (`n ≥ 2`), the `k`-step random walk transition probabilities satisfy
`|(M^k)_{v, u} - (d(u) / (2m)) (1 + (-1)^{k + 1_{v ∈ X} + 1_{u ∈ X}})| ≤ √K (1 - (λ/K)²/8)^k`. -/
theorem cor_mixingtime (G : SimpleGraph V) [DecidableRel G.Adj] {lam K : ℝ}
    (hlam : 0 < lam) (hK : 1 ≤ K) (h2 : 2 ≤ Fintype.card V)
    (hd : ∀ v : V, 0 < G.degree v)
    (hreg : IsKAlmostRegular G K) (hexp : IsExpander G lam)
    {X Y : Finset V} (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V))
    (hdisj : Disjoint X Y) (hcov : X ∪ Y = Finset.univ)
    {k : ℕ} (hk : 1 ≤ k) (v u : V) :
    |((walkMatrix G) ^ k) v u -
      ((G.degree u : ℝ) / (2 * (G.edgeFinset.card : ℝ))) *
        (1 + (-1 : ℝ) ^ (k + (if v ∈ X then 1 else 0) + (if u ∈ X then 1 else 0)))| ≤
      Real.sqrt K * (1 - (1 / 8 : ℝ) * (lam / K) ^ 2) ^ k := by
  by_cases h3 : 3 ≤ Fintype.card V
  · have hconn : G.Connected := hexp.connected hlam (avgDegree_pos_of_deg_pos (by omega) hd)
    have hmc := lemma_markovchain G hconn h3 hbip hdisj hcov hk v u
    have hcheeg := thm_lovasz_cheeger G h2 hd
    have hcond := lemma_boundingconductance G hlam hK h2 hd hreg hexp
    have heig2_nn : 0 ≤ eigenvalue2 G h2 :=
      (normAdjMatrix_bipart_spectral G hconn h3 hbip hdisj).2.2.2.2.1
    have hsq : (lam / K) ^ 2 ≤ (conductance G) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hlam.le (by linarith)) hcond 2
    have heig2_ub : eigenvalue2 G h2 ≤ 1 - (1 / 8 : ℝ) * (lam / K) ^ 2 := by linarith
    have hdeg_ratio : (G.degree u : ℝ) / (G.degree v : ℝ) ≤ K := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr (hd v))]
      exact hreg.degree_le_mul_degree (by linarith) u v
    exact hmc.trans (mul_le_mul (Real.sqrt_le_sqrt hdeg_ratio)
      (pow_le_pow_left₀ heig2_nn heig2_ub k) (pow_nonneg heig2_nn k) (Real.sqrt_nonneg K))
  · have hcard2 : Fintype.card V = 2 := by omega
    have hlam_le : lam ≤ 1 := isExpander_le_one h2 hd hexp
    have hbase_nn : 0 ≤ 1 - (1 / 8 : ℝ) * (lam / K) ^ 2 := by
      have h1 : lam / K ≤ 1 := (div_le_one (by linarith)).mpr (hlam_le.trans hK)
      have h2' : (lam / K) ^ 2 ≤ 1 := by
        nlinarith [div_nonneg hlam.le (by linarith : (0 : ℝ) ≤ K)]
      linarith
    have hadj_iff : ∀ a b : V, G.Adj a b ↔ a ≠ b := by
      intro a b
      constructor
      · exact G.ne_of_adj
      · intro hab
        have hnb : (G.neighborFinset a).Nonempty :=
          Finset.card_pos.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hd a)
        obtain ⟨c, hc⟩ := hnb
        have hac : G.Adj a c := by simpa [SimpleGraph.mem_neighborFinset] using hc
        have hne_ac : a ≠ c := G.ne_of_adj hac
        have hcb : c = b := by
          have huniv : ({a, b} : Finset V) = Finset.univ := by
            apply Finset.eq_univ_of_card; rw [Finset.card_pair hab, hcard2]
          rcases Finset.mem_insert.mp (huniv.symm ▸ Finset.mem_univ c) with rfl | hcb'
          · exact absurd rfl hne_ac
          · exact Finset.mem_singleton.mp hcb'
        rwa [← hcb]
    have hdeg1 : ∀ a : V, G.degree a = 1 := fun a => by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have heq : G.neighborFinset a = Finset.univ.erase a := by
        ext b; simp [SimpleGraph.mem_neighborFinset, hadj_iff, eq_comm]
      rw [heq, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hcard2]
    have hm1 : G.edgeFinset.card = 1 := by
      have hsum := G.sum_degrees_eq_twice_card_edges
      simp [hdeg1, hcard2] at hsum; omega
    have hpow_exact : ∀ (t : ℕ) (a b : V),
        ((walkMatrix G) ^ t) a b =
          (1 / 2 : ℝ) *
            (1 + (-1 : ℝ) ^ (t + (if a ∈ X then 1 else 0) + (if b ∈ X then 1 else 0))) := by
      intro t
      induction t with
      | zero =>
        intro a b
        rw [pow_zero, Matrix.one_apply]
        by_cases hab : a = b
        · subst hab; simp only [↓reduceIte]
          have : (0 + (if a ∈ X then 1 else 0) + (if a ∈ X then 1 else 0)) =
              2 * (if a ∈ X then 1 else 0) := by omega
          rw [this, pow_mul]; norm_num
        · simp only [hab, ↓reduceIte]
          have hprod := bipart_sign_mul hbip hdisj ((hadj_iff a b).mpr hab)
          rw [zero_add, pow_add, hprod]; norm_num
      | succ t ih =>
        intro a b
        have hnb : (G.neighborFinset b).Nonempty :=
          Finset.card_pos.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hd b)
        obtain ⟨b', hb'⟩ := hnb
        have hbb' : G.Adj b b' := by simpa [SimpleGraph.mem_neighborFinset] using hb'
        have hne_bb' : b ≠ b' := G.ne_of_adj hbb'
        have hsum_single :
            ((walkMatrix G) ^ (t + 1)) a b = ((walkMatrix G) ^ t) a b' * walkMatrix G b' b := by
          rw [pow_succ, Matrix.mul_apply]
          refine Finset.sum_eq_single b' ?_ (fun h => absurd (Finset.mem_univ _) h)
          intro w _ hwb'
          have hwb : w = b := by
            have huniv : ({b, b'} : Finset V) = Finset.univ := by
              apply Finset.eq_univ_of_card; rw [Finset.card_pair hne_bb', hcard2]
            rcases Finset.mem_insert.mp (huniv.symm ▸ Finset.mem_univ w) with rfl | hw
            · rfl
            · exact absurd (Finset.mem_singleton.mp hw) hwb'
          subst hwb; simp [walkMatrix_apply]
        rw [hsum_single, ih a b', walkMatrix_apply]
        simp only [G.adj_symm hbb', ↓reduceIte, hdeg1 b', Nat.cast_one, div_one, mul_one]
        have hsign : (-1 : ℝ) ^ (if b' ∈ X then 1 else 0) =
            -((-1 : ℝ) ^ (if b ∈ X then 1 else 0)) := by
          have hprod := bipart_sign_mul hbip hdisj hbb'
          revert hprod; split_ifs <;> norm_num
        have heq_pow :
            (-1 : ℝ) ^ (t + (if a ∈ X then 1 else 0) + (if b' ∈ X then 1 else 0)) =
              (-1 : ℝ) ^ (t + 1 + (if a ∈ X then 1 else 0) + (if b ∈ X then 1 else 0)) := by
          rw [pow_add, pow_add, pow_add, pow_add, pow_add, hsign]; ring
        rw [heq_pow]
    rw [hpow_exact k v u, hdeg1 u, hm1]
    simp only [Nat.cast_one, mul_one, sub_self, abs_zero]
    exact mul_nonneg (Real.sqrt_nonneg K) (pow_nonneg hbase_nn k)

/-- Monotonicity of bipartite mixing time: if `G` has mixing time `k`, then `G` also has mixing
time `k'` for every `k' ≥ k`. -/
theorem hasMixingTime_mono (G : SimpleGraph V) [DecidableRel G.Adj] {X Y : Finset V} {k k' : ℕ}
    (hmix : HasMixingTime G X Y k) (hk : k ≤ k') :
    HasMixingTime G X Y k' := by
  rw [hasMixingTime_def] at hmix ⊢
  obtain ⟨hbip, hdisj, hcov, hd, hbound⟩ := hmix
  refine ⟨hbip, hdisj, hcov, hd, ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => simpa using hbound
  | succ d ih =>
    intro v u
    set t := k + d
    have hsucc : k + (d + 1) = t + 1 := by omega
    rw [hsucc, pow_succ', Matrix.mul_apply]
    let q : V → ℝ := fun w =>
      ((G.degree u : ℝ) / (2 * (G.edgeFinset.card : ℝ))) *
        (1 + (-1 : ℝ) ^ (t + (if w ∈ X then 1 else 0) + (if u ∈ X then 1 else 0)))
    let q' : ℝ :=
      ((G.degree u : ℝ) / (2 * (G.edgeFinset.card : ℝ))) *
        (1 + (-1 : ℝ) ^ (t + 1 + (if v ∈ X then 1 else 0) + (if u ∈ X then 1 else 0)))
    have hq_eq : ∀ w : V, G.Adj v w → q w = q' := by
      intro w hvw
      dsimp [q, q']; congr 2
      have hsign : (-1 : ℝ) ^ (if w ∈ X then 1 else 0) =
          -((-1 : ℝ) ^ (if v ∈ X then 1 else 0)) := by
        have hprod := bipart_sign_mul hbip hdisj hvw
        revert hprod; split_ifs <;> norm_num
      rw [pow_add, pow_add, pow_add, pow_add, pow_add, hsign]; ring
    have hrow : ∑ w : V, walkMatrix G v w = 1 := walkMatrix_row_sum G (hd v)
    have hq_sum : q' = ∑ w : V, walkMatrix G v w * q w := by
      calc q' = (∑ w : V, walkMatrix G v w) * q' := by rw [hrow, one_mul]
        _ = ∑ w : V, walkMatrix G v w * q' := Finset.sum_mul _ _ _
        _ = ∑ w : V, walkMatrix G v w * q w :=
            Finset.sum_congr rfl fun w _ => by
              by_cases hvw : G.Adj v w
              · rw [hq_eq w hvw]
              · simp [walkMatrix_apply, hvw]
    have hdiff : (∑ w : V, walkMatrix G v w * ((walkMatrix G) ^ t) w u) - q' =
        ∑ w : V, walkMatrix G v w * (((walkMatrix G) ^ t) w u - q w) := by
      rw [hq_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => by ring
    rw [hdiff]
    calc |∑ w : V, walkMatrix G v w * (((walkMatrix G) ^ t) w u - q w)|
        ≤ ∑ w : V, |walkMatrix G v w * (((walkMatrix G) ^ t) w u - q w)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ w : V, walkMatrix G v w * |((walkMatrix G) ^ t) w u - q w| :=
          Finset.sum_congr rfl fun w _ => by
            rw [abs_mul, abs_of_nonneg (walkMatrix_nonneg G v w)]
      _ ≤ ∑ w : V, walkMatrix G v w * (1 / (Fintype.card V : ℝ) ^ 2) :=
          Finset.sum_le_sum fun w _ =>
            mul_le_mul_of_nonneg_left (ih w u) (walkMatrix_nonneg G v w)
      _ = (∑ w : V, walkMatrix G v w) * (1 / (Fintype.card V : ℝ) ^ 2) :=
          (Finset.sum_mul _ _ _).symm
      _ = 1 / (Fintype.card V : ℝ) ^ 2 := by rw [hrow, one_mul]

/-- The probability that a length-`t` walk starting at `v` ends in a subset `S` equals the sum of
the transition probabilities `(M^t)_{v, u}` over `u ∈ S`. -/
theorem rwProb_last_mem_eq_sum_pow (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (t : ℕ) (S : Finset V) :
    rwProb G v t (fun w => w (Fin.last t) ∈ S) = ∑ u ∈ S, ((walkMatrix G) ^ t) v u := by
  classical
  simp_rw [← rwProb_last_eq_pow G v _ t, rwProb_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hmem : w (Fin.last t) ∈ S
  · simp only [hmem, ↓reduceIte]
    rw [Finset.sum_eq_single (w (Fin.last t))]
    · simp
    · intro u _ hu; simp [hu.symm]
    · intro h; exact absurd hmem h
  · simp only [hmem, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun u hu => ?_
    have hne : w (Fin.last t) ≠ u := fun h => hmem (h ▸ hu)
    simp [hne]

/-- **Corollary 2.13(i)** (matrix-sum form): after `k' ≥ k` steps from `v`, the sum of transition
probabilities into `S` is at most `(4K / n) |S|`. -/
theorem mixing_time_set_upper_sum (G : SimpleGraph V) [DecidableRel G.Adj] {K : ℝ}
    (hK : 1 ≤ K) (hreg : IsKAlmostRegular G K)
    {X Y : Finset V} {k k' : ℕ} (hmix : HasMixingTime G X Y k) (hk : k ≤ k')
    (v : V) (S : Finset V) :
    ∑ u ∈ S, ((walkMatrix G) ^ k') v u ≤ (4 * K / (Fintype.card V : ℝ)) * (S.card : ℝ) := by
  have hmix' := hasMixingTime_mono G hmix hk
  rw [hasMixingTime_def] at hmix'
  obtain ⟨_, _, _, hd, hbound⟩ := hmix'
  have hne : Nonempty V := ⟨v⟩
  have hn : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by linarith
  have hm : 0 < G.edgeFinset.card := edgeFinset_card_pos_of_deg_pos Fintype.card_pos hd
  have hmR : (0 : ℝ) < (G.edgeFinset.card : ℝ) := Nat.cast_pos.mpr hm
  obtain ⟨v₀, hv₀⟩ := G.exists_minimal_degree_vertex
  have hmin_pos : (0 : ℝ) < (G.minDegree : ℝ) := by rw [hv₀]; exact Nat.cast_pos.mpr (hd v₀)
  have h2m_lb : (Fintype.card V : ℝ) * (G.minDegree : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) := by
    have h1 := minDegree_le_avgDegree G; rw [avgDegree_def, le_div_iff₀ hn_pos] at h1; linarith
  have hterm : ∀ u : V, ((walkMatrix G) ^ k') v u ≤ 4 * K / (Fintype.card V : ℝ) := fun u => by
    have hb := (abs_le.mp (hbound v u)).2
    have hpow_le : (-1 : ℝ) ^ (k' + (if v ∈ X then 1 else 0) + (if u ∈ X then 1 else 0)) ≤ 1 := by
      rcases neg_one_pow_eq_or ℝ (k' + (if v ∈ X then 1 else 0) + (if u ∈ X then 1 else 0)) with
        h | h <;> linarith
    have hdeg_le : (G.degree u : ℝ) ≤ K * (G.minDegree : ℝ) :=
      (by exact_mod_cast G.degree_le_maxDegree u : (G.degree u : ℝ) ≤ (G.maxDegree : ℝ)).trans
        ((isKAlmostRegular_iff G K).mp hreg)
    have hmain_le : (G.degree u : ℝ) / (G.edgeFinset.card : ℝ) ≤ 2 * K / (Fintype.card V : ℝ) := by
      rw [div_le_div_iff₀ hmR hn_pos]; nlinarith
    have herr_le : 1 / (Fintype.card V : ℝ) ^ 2 ≤ 2 * K / (Fintype.card V : ℝ) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]; nlinarith
    have hstat_le :
        ((G.degree u : ℝ) / (2 * (G.edgeFinset.card : ℝ))) *
          (1 + (-1 : ℝ) ^ (k' + (if v ∈ X then 1 else 0) + (if u ∈ X then 1 else 0))) ≤
          (G.degree u : ℝ) / (G.edgeFinset.card : ℝ) := by
      have hnn : 0 ≤ (G.degree u : ℝ) / (2 * (G.edgeFinset.card : ℝ)) := by positivity
      calc ((G.degree u : ℝ) / (2 * (G.edgeFinset.card : ℝ))) *
            (1 + (-1 : ℝ) ^ (k' + (if v ∈ X then 1 else 0) + (if u ∈ X then 1 else 0)))
          ≤ ((G.degree u : ℝ) / (2 * (G.edgeFinset.card : ℝ))) * 2 :=
            mul_le_mul_of_nonneg_left (by linarith) hnn
        _ = (G.degree u : ℝ) / (G.edgeFinset.card : ℝ) := by field_simp [hmR.ne']
    have hsum4 : 2 * K / (Fintype.card V : ℝ) + 2 * K / (Fintype.card V : ℝ) =
        4 * K / (Fintype.card V : ℝ) := by ring
    linarith
  calc ∑ u ∈ S, ((walkMatrix G) ^ k') v u
      ≤ ∑ _u ∈ S, (4 * K / (Fintype.card V : ℝ)) := Finset.sum_le_sum fun u _ => hterm u
    _ = (4 * K / (Fintype.card V : ℝ)) * (S.card : ℝ) := by simp [mul_comm]

/-- **Corollary 2.13(i)** (`main.tex:267-268`): for any set `S ⊆ V`, the probability that a random
walk starting at `v` ends in `S` after `k' ≥ k` steps is at most `(4K / n) |S|`. -/
theorem mixing_time_set_upper (G : SimpleGraph V) [DecidableRel G.Adj] {K : ℝ}
    (hK : 1 ≤ K) (hreg : IsKAlmostRegular G K)
    {X Y : Finset V} {k k' : ℕ} (hmix : HasMixingTime G X Y k) (hk : k ≤ k')
    (v : V) (S : Finset V) :
    rwProb G v k' (fun w => w (Fin.last k') ∈ S) ≤
      (4 * K / (Fintype.card V : ℝ)) * (S.card : ℝ) := by
  rw [rwProb_last_mem_eq_sum_pow]
  exact mixing_time_set_upper_sum G hK hreg hmix hk v S

/-- **Corollary 2.13(ii)** (unified parity form): whenever `k' + 1_{v ∈ X} + 1_{u ∈ X}` is even
and `k' ≥ k`, the transition probability `(M^{k'})_{v, u}` is at least `1 / (K n)`. -/
theorem mixing_time_point_lower_of_even (G : SimpleGraph V) [DecidableRel G.Adj] {K : ℝ}
    (hK : 1 ≤ K) (hKn : K ≤ (Fintype.card V : ℝ)) (hreg : IsKAlmostRegular G K)
    {X Y : Finset V} {k k' : ℕ} (hmix : HasMixingTime G X Y k) (hk : k ≤ k')
    {v u : V} (heven : Even (k' + (if v ∈ X then 1 else 0) + (if u ∈ X then 1 else 0))) :
    1 / (K * (Fintype.card V : ℝ)) ≤ ((walkMatrix G) ^ k') v u := by
  have hmix' := hasMixingTime_mono G hmix hk
  rw [hasMixingTime_def] at hmix'
  obtain ⟨_, _, _, hd, hbound⟩ := hmix'
  have hne : Nonempty V := ⟨v⟩
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hm : 0 < G.edgeFinset.card := edgeFinset_card_pos_of_deg_pos Fintype.card_pos hd
  have hmR : (0 : ℝ) < (G.edgeFinset.card : ℝ) := Nat.cast_pos.mpr hm
  have h2m_ub : 2 * (G.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) * K * (G.degree u : ℝ) := by
    have h1 := avgDegree_le_maxDegree G; rw [avgDegree_def, div_le_iff₀ hn_pos] at h1
    have h2 : (G.maxDegree : ℝ) ≤ K * (G.degree u : ℝ) :=
      ((isKAlmostRegular_iff G K).mp hreg).trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast G.minDegree_le_degree u) (by linarith))
    nlinarith
  have hlb := (abs_le.mp (hbound v u)).1
  rw [Even.neg_one_pow heven] at hlb
  have hmain_eq : ((G.degree u : ℝ) / (2 * (G.edgeFinset.card : ℝ))) * (1 + 1) =
      (G.degree u : ℝ) / (G.edgeFinset.card : ℝ) := by field_simp [hmR.ne']; ring
  rw [hmain_eq] at hlb
  have hdu_lb : 2 / (K * (Fintype.card V : ℝ)) ≤ (G.degree u : ℝ) / (G.edgeFinset.card : ℝ) := by
    rw [div_le_div_iff₀ (mul_pos (by linarith) hn_pos) hmR]; linarith
  have herr_ub : 1 / (Fintype.card V : ℝ) ^ 2 ≤ 1 / (K * (Fintype.card V : ℝ)) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) (mul_pos (by linarith) hn_pos)]; nlinarith
  have hsub21 : 2 / (K * (Fintype.card V : ℝ)) - 1 / (K * (Fintype.card V : ℝ)) =
      1 / (K * (Fintype.card V : ℝ)) := by ring
  linarith

/-- **Corollary 2.13(ii)** (`main.tex:269`): if `k' ≥ k` is even (resp. odd), then a random walk
starting at `v ∈ X` ends at any given `u ∈ X` (resp. `u ∈ Y`) with probability at least
`1 / (K n)`. -/
theorem mixing_time_point_lower (G : SimpleGraph V) [DecidableRel G.Adj] {K : ℝ}
    (hK : 1 ≤ K) (hKn : K ≤ (Fintype.card V : ℝ)) (hreg : IsKAlmostRegular G K)
    {X Y : Finset V} {k k' : ℕ} (hmix : HasMixingTime G X Y k) (hk : k ≤ k')
    {v u : V} (hv : v ∈ X) (hpar : (Even k' ∧ u ∈ X) ∨ (Odd k' ∧ u ∈ Y)) :
    1 / (K * (Fintype.card V : ℝ)) ≤ ((walkMatrix G) ^ k') v u := by
  have hdisj : Disjoint X Y := ((hasMixingTime_def G X Y k) ▸ hmix).2.1
  have heven : Even (k' + (if v ∈ X then 1 else 0) + (if u ∈ X then 1 else 0)) := by
    rcases hpar with ⟨⟨m, rfl⟩, hu⟩ | ⟨⟨m, rfl⟩, hu⟩
    · simp only [hv, hu, ↓reduceIte]; exact ⟨m + 1, by omega⟩
    · have huX : u ∉ X := Finset.disjoint_right.mp hdisj hu
      simp only [hv, huX, ↓reduceIte]; exact ⟨m + 1, by omega⟩
  exact mixing_time_point_lower_of_even G hK hKn hreg hmix hk heven

/-- **Corollary 2.13(iii)** (`main.tex:270-272`): every bipartite `K`-almost-regular `λ`-expander
on `n ≥ 4` vertices with `K ≤ n` and no isolated vertices has a mixing time
`k ≤ (30 K² / λ²) log n`. -/
theorem mixing_time_of_expander (G : SimpleGraph V) [DecidableRel G.Adj] {lam K : ℝ}
    (hlam : 0 < lam) (hK : 1 ≤ K) (hKn : K ≤ (Fintype.card V : ℝ))
    (h4 : 4 ≤ Fintype.card V) (hd : ∀ v : V, 0 < G.degree v)
    (hreg : IsKAlmostRegular G K) (hexp : IsExpander G lam)
    {X Y : Finset V} (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V))
    (hdisj : Disjoint X Y) (hcov : X ∪ Y = Finset.univ) :
    ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ (30 * K ^ 2 / lam ^ 2) * Real.log (Fintype.card V) ∧
      HasMixingTime G X Y k := by
  have h2 : 2 ≤ Fintype.card V := by omega
  have hn4 : (4 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h4
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by linarith
  have hlog_gt_one : 1 < Real.log (Fintype.card V : ℝ) := by
    have hexp_lt : Real.exp 1 < (Fintype.card V : ℝ) :=
      lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith)
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp_lt
  have hlam_le : lam ≤ 1 := isExpander_le_one h2 hd hexp
  have hKlam_ge : 1 ≤ K ^ 2 / lam ^ 2 := by rw [one_le_div (sq_pos_of_pos hlam)]; nlinarith
  let t : ℝ := (20 * K ^ 2 / lam ^ 2) * Real.log (Fintype.card V : ℝ)
  have ht_ge : 20 ≤ t := by
    dsimp [t]
    have : 20 * (K ^ 2 / lam ^ 2) * Real.log (Fintype.card V : ℝ) =
        (20 * K ^ 2 / lam ^ 2) * Real.log (Fintype.card V : ℝ) := by ring
    rw [← this]; nlinarith
  let k : ℕ := Nat.ceil t
  have hk_ge_t : t ≤ (k : ℝ) := Nat.le_ceil t
  have hk1 : 1 ≤ k := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (k : ℝ))
  have hk_ub : (k : ℝ) ≤ (30 * K ^ 2 / lam ^ 2) * Real.log (Fintype.card V : ℝ) := by
    have hlt : (k : ℝ) < t + 1 := Nat.ceil_lt_add_one (by linarith)
    have hgap : 1 ≤ (10 * K ^ 2 / lam ^ 2) * Real.log (Fintype.card V : ℝ) := by
      have : 10 * (K ^ 2 / lam ^ 2) * Real.log (Fintype.card V : ℝ) =
          (10 * K ^ 2 / lam ^ 2) * Real.log (Fintype.card V : ℝ) := by ring
      rw [← this]; nlinarith
    have hsum : t + (10 * K ^ 2 / lam ^ 2) * Real.log (Fintype.card V : ℝ) =
        (30 * K ^ 2 / lam ^ 2) * Real.log (Fintype.card V : ℝ) := by dsimp [t]; ring
    linarith
  refine ⟨k, hk1, hk_ub, ?_⟩
  rw [hasMixingTime_def]
  refine ⟨hbip, hdisj, hcov, hd, fun v u => ?_⟩
  refine (cor_mixingtime G hlam hK h2 hd hreg hexp hbip hdisj hcov hk1 v u).trans ?_
  set r : ℝ := (1 / 8 : ℝ) * (lam / K) ^ 2
  have hr_le : r ≤ 1 / 8 := by
    dsimp [r]
    have h1 : lam / K ≤ 1 := (div_le_one (by linarith)).mpr (hlam_le.trans hK)
    have h2' : (lam / K) ^ 2 ≤ 1 := by nlinarith [div_nonneg hlam.le (by linarith : (0 : ℝ) ≤ K)]
    linarith
  have h1mr_nn : 0 ≤ 1 - r := by linarith
  have hpow_exp : (1 - r) ^ k ≤ Real.exp (-(k : ℝ) * r) := by
    have h1mr_exp : 1 - r ≤ Real.exp (-r) := by have := Real.add_one_le_exp (-r); linarith
    calc (1 - r) ^ k
        ≤ (Real.exp (-r)) ^ k := pow_le_pow_left₀ h1mr_nn h1mr_exp k
      _ = Real.exp ((k : ℝ) * (-r)) := (Real.exp_nat_mul (-r) k).symm
      _ = Real.exp (-(k : ℝ) * r) := by ring_nf
  have h2rk : 5 * Real.log (Fintype.card V : ℝ) ≤ 2 * (k : ℝ) * r := by
    have h2tr : 2 * t * r = 5 * Real.log (Fintype.card V : ℝ) := by
      dsimp [t, r]; field_simp [hlam.ne', (by linarith : K ≠ 0)]; ring
    have hr_nn : 0 ≤ r := by dsimp [r]; positivity
    nlinarith
  have hexp_sq : (Real.exp (-(k : ℝ) * r)) ^ 2 ≤ ((Fintype.card V : ℝ) ^ 5)⁻¹ := by
    rw [sq, ← Real.exp_add]
    calc Real.exp (-(k : ℝ) * r + -(k : ℝ) * r)
        ≤ Real.exp (-(5 * Real.log (Fintype.card V : ℝ))) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (5 * Real.log (Fintype.card V : ℝ)))⁻¹ := Real.exp_neg _
      _ = ((Real.exp (Real.log (Fintype.card V : ℝ))) ^ 5)⁻¹ := by
          rw [← Real.exp_nat_mul]; norm_num
      _ = ((Fintype.card V : ℝ) ^ 5)⁻¹ := by rw [Real.exp_log hn_pos]
  have hsq_le : (Real.sqrt K * (1 - r) ^ k) ^ 2 ≤ (1 / (Fintype.card V : ℝ) ^ 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    calc K * ((1 - r) ^ k) ^ 2
        ≤ (Fintype.card V : ℝ) * (Real.exp (-(k : ℝ) * r)) ^ 2 :=
          mul_le_mul hKn (pow_le_pow_left₀ (pow_nonneg h1mr_nn k) hpow_exp 2)
            (sq_nonneg _) hn_pos.le
      _ ≤ (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) ^ 5)⁻¹ :=
          mul_le_mul_of_nonneg_left hexp_sq hn_pos.le
      _ = (1 / (Fintype.card V : ℝ) ^ 2) ^ 2 := by field_simp [hn_pos.ne']
  have hlhs_nn : 0 ≤ Real.sqrt K * (1 - r) ^ k :=
    mul_nonneg (Real.sqrt_nonneg K) (pow_nonneg h1mr_nn k)
  have hrhs_nn : 0 ≤ 1 / (Fintype.card V : ℝ) ^ 2 := by positivity
  nlinarith

/-- **Corollary 2.13** (`main.tex:264-278`): combined mixing-time properties for a
`K`-almost-regular bipartite graph on `n ≥ 4` vertices with `K ≤ n` and mixing time `k`:
(i) upper bound `(4K / n) |S|` on hitting any set `S` after `k' ≥ k` steps;
(ii) lower bound `1 / (K n)` on reaching any parity-compatible vertex after `k' ≥ k` steps;
(iii) existence of a mixing time `k₀ ≤ (30 K² / λ²) log n` whenever `G` is a `λ`-expander. -/
theorem cor_mixing_time_for_sets (G : SimpleGraph V) [DecidableRel G.Adj] {K : ℝ}
    (hK : 1 ≤ K) (hKn : K ≤ (Fintype.card V : ℝ)) (h4 : 4 ≤ Fintype.card V)
    (hreg : IsKAlmostRegular G K)
    {X Y : Finset V} {k : ℕ} (hmix : HasMixingTime G X Y k) :
    (∀ (S : Finset V) (v : V) (k' : ℕ), k ≤ k' →
      rwProb G v k' (fun w => w (Fin.last k') ∈ S) ≤
        (4 * K / (Fintype.card V : ℝ)) * (S.card : ℝ)) ∧
    (∀ (k' : ℕ), k ≤ k' → ∀ (v u : V), v ∈ X →
      ((Even k' ∧ u ∈ X) ∨ (Odd k' ∧ u ∈ Y)) →
      1 / (K * (Fintype.card V : ℝ)) ≤ rwProb G v k' (fun w => w (Fin.last k') = u)) ∧
    (∀ (lam : ℝ), 0 < lam → IsExpander G lam →
      ∃ k₀ : ℕ, 1 ≤ k₀ ∧ (k₀ : ℝ) ≤ (30 * K ^ 2 / lam ^ 2) * Real.log (Fintype.card V) ∧
        HasMixingTime G X Y k₀) := by
  have hmix' := hmix
  rw [hasMixingTime_def] at hmix'
  obtain ⟨hbip, hdisj, hcov, hd, _⟩ := hmix'
  refine ⟨fun S v k' hk' => mixing_time_set_upper G hK hreg hmix hk' v S, ?_, ?_⟩
  · intro k' hk' v u hv hpar
    rw [rwProb_last_eq_pow]
    exact mixing_time_point_lower G hK hKn hreg hmix hk' hv hpar
  · intro lam hlam hexp
    exact mixing_time_of_expander G hlam hK hKn h4 hd hreg hexp hbip hdisj hcov

end MainResults

end Papers.arxiv_2306_09157
