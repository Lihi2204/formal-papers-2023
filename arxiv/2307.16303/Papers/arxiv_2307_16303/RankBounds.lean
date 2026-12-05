module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V A Kandappan, Vaishnavi Gujjula, Sivaram
   Ambikasaran, "HODLR3D: Hierarchical matrices for $N$-body problems in three dimensions",
   arXiv:2307.16303 (v1), https://arxiv.org/abs/2307.16303. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16303.MultipoleRank

import Mathlib.Tactic.Ring

/-!
# Rank Growth of 3D Laplace Off-Diagonal Interactions (`tm:ranks3D`)

Proves all four cases of Theorem 1 (`\label{tm:ranks3D}`), establishes the unified non-asymptotic
theorem `tm_ranks3D`, and constructs an explicit non-vacuity witness on a 3D octree cube
(`tm_ranks3D_concrete_witness`). Asymptotic `IsBigO` scaling and Section 3 counterexamples are
formalized in `RankScalingAndErrata.lean`.

## Main declarations

- `tm_ranks3D_case_i`, `tm_ranks3D_case_ii`, `tm_ranks3D_case_iii`, `tm_ranks3D_case_iv`:
  non-asymptotic rank and `< ε` error bounds for well-separated, vertex-, edge-, and face-sharing
  octree boxes (`\label{tm:ranks3D}`).
- `tauBound`, `tauBound_wellSeparated`, `tauBound_vertex`, `tauBound_edge`, `tauBound_face`,
  `tm_ranks3D`: unified Theorem 1 across all distinct-box interaction types.
- `tm_ranks3D_concrete_witness`: concrete 8-charge vertex-sharing witness verifying joint
  satisfiability on `B = [0, 2]^3`.

## Source correspondence

- `mainArticle.tex`: `\label{tm:ranks3D}`,
  `\label{sec:Proof}` (lines 446–674).
-/

@[expose] public section

namespace Papers.arxiv_2307_16303

open scoped Matrix

section Helpers

private lemma mul_sum_fin_pow (r : ℝ) (L : ℕ) :
    (r - 1) * ∑ k : Fin L, r ^ k.val = r ^ L - 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ r ^ k)]
  induction L with
  | zero => simp
  | succ L ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

private lemma sum_geom_two_eq (L : ℕ) :
    ∑ k : Fin L, (2 : ℝ) ^ k.val = (2 : ℝ) ^ L - 1 := by
  have h := mul_sum_fin_pow 2 L
  linarith

private lemma multipoleOrder_rescaled {Q a rmin ε s c : ℝ} (hs : 0 < s) (hc : 0 < c)
    (har : a < rmin) (hε : 0 < ε) :
    multipoleOrder Q (a / s) (rmin / s) (s * (ε / c)) =
      multipoleOrder (c * Q) a rmin ε := by
  by_cases hQ : Q ≤ 0
  · rw [multipoleOrder_of_nonpos hQ,
      multipoleOrder_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc.le hQ)]
  · have hQp : 0 < Q := lt_of_not_ge hQ
    rw [multipoleOrder_def, multipoleOrder_def]
    simp only [hQ, ↓reduceIte, not_le.mpr (mul_pos hc hQp)]
    have hrat : (rmin / s) / (a / s) = rmin / a := div_div_div_cancel_right₀ hs.ne' _ _
    have hdiff : rmin - a ≠ 0 := (sub_pos.mpr har).ne'
    have harg : Q / ((rmin / s - a / s) * (s * (ε / c))) = c * Q / ((rmin - a) * ε) := by
      field_simp [hs.ne', hc.ne', hε.ne', hdiff]
    rw [hrat, harg]

private lemma cubeIso_reduce_rank_approx {M N L C₀ R : ℕ} {B1 : Cube3D} {q : Fin N → ℝ}
    {z : Fin N → EuclideanSpace ℝ (Fin 3)} {w : Fin M → EuclideanSpace ℝ (Fin 3)} {ε : ℝ}
    (hz : IsQuasiUniformInCube B1 L C₀ z)
    {σ : Equiv.Perm (Fin 3)} {s : Fin 3 → ℝ} {v : EuclideanSpace ℝ (Fin 3)}
    (hs : ∀ e, s e = 1 ∨ s e = -1)
    (hv : ∀ e, v (σ e) = if s e = 1 then B1.origin (σ e) else B1.origin (σ e) + B1.side)
    (hsolve :
      IsQuasiUniformInCube (canonCube B1.side B1.side_pos) L C₀ (fun j ↦ cubeIso σ s v (z j)) →
        ∃ Atilde : Matrix (Fin M) (Fin N) ℝ,
          Atilde.rank ≤ R ∧
            ∀ i : Fin M,
              |laplacePotential q (fun j ↦ cubeIso σ s v (z j)) (cubeIso σ s v (w i)) -
                (Atilde *ᵥ q) i| < ε) :
    ∃ Atilde : Matrix (Fin M) (Fin N) ℝ,
      Atilde.rank ≤ R ∧ ∀ i : Fin M, |laplacePotential q z (w i) - (Atilde *ᵥ q) i| < ε := by
  obtain ⟨Atilde, hrank, herr⟩ := hsolve (cubeIso_isQuasiUniform rfl hs hv hz)
  refine ⟨Atilde, hrank, fun i ↦ ?_⟩
  rw [← laplacePotential_cubeIso hs v q z (w i)]
  exact herr i

private lemma card_filter_exists_octreeCell_le {N L C₀ : ℕ} {β : Type*} [Fintype β]
    {B : Cube3D} {z : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hz : IsQuasiUniformInCube B L C₀ z) (c : β → OctreeCoord L)
    (S : Finset (Fin N)) (hS : ∀ j ∈ S, ∃ b : β, octreeCell B L (z j) = c b) :
    S.card ≤ C₀ * Fintype.card β := by
  classical
  have hsub : S ⊆ Finset.univ.biUnion fun b : β ↦
      Finset.univ.filter (fun j : Fin N ↦ octreeCell B L (z j) = c b) := by
    intro j hj
    rcases hS j hj with ⟨b, hb⟩
    exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b,
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hb⟩⟩
  calc S.card
      ≤ (Finset.univ.biUnion fun b : β ↦
          Finset.univ.filter (fun j : Fin N ↦ octreeCell B L (z j) = c b)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ b : β, (Finset.univ.filter (fun j : Fin N ↦ octreeCell B L (z j) = c b)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _b : β, C₀ := Finset.sum_le_sum fun b _ ↦ card_octreeCell_le_of_isQuasiUniform hz (c b)
    _ = C₀ * Fintype.card β := by simp [Nat.mul_comm]

private lemma ancCoord_subcube_bounds {B : Cube3D} {k L : ℕ} (hk : k ≤ L)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ B.toSet) (e : Fin 3) :
    B.origin e + ((ancCoord k hk (octreeCell B L z) e).val : ℝ) * (B.side / 2 ^ k) ≤ z e ∧
      z e ≤ B.origin e +
        (((ancCoord k hk (octreeCell B L z) e).val : ℝ) + 1) * (B.side / 2 ^ k) := by
  have hmem := B.subcube_subset_ancCoord k hk (octreeCell B L z) (mem_subcube_octreeCell hz L) e
  simp only [Cube3D.subcube_origin_apply, Cube3D.subcube_side] at hmem
  exact ⟨hmem.1, by linarith [hmem.2]⟩

end Helpers

section Theorem1Cases

/-- **Theorem 1 (`\label{tm:ranks3D}`), Case (i)** (boxes at distance at least `l`):
for charges `q` inside `B1` (`B1.side = l`) and targets `w` inside `B2` with
`l ≤ setDist B1.toSet B2.toSet`, there exists a matrix `Atilde` of rank at most `(p + 1)^2`
achieving `< ε` potential error, where `p = multipoleOrder Q (l * √3 / 2) (3 * l / 2) ε`. -/
theorem tm_ranks3D_case_i {M N : ℕ} (B1 B2 : Cube3D) {q : Fin N → ℝ}
    {z : Fin N → EuclideanSpace ℝ (Fin 3)} {w : Fin M → EuclideanSpace ℝ (Fin 3)}
    (hz : ∀ j : Fin N, z j ∈ B1.toSet) (hw : ∀ i : Fin M, w i ∈ B2.toSet)
    (hsep : B1.side ≤ setDist B1.toSet B2.toSet) {ε : ℝ} (hε : 0 < ε) :
    let l := B1.side
    let Q := ∑ j : Fin N, |q j|
    let p := multipoleOrder Q (l * Real.sqrt 3 / 2) (3 * l / 2) ε
    ∃ Atilde : Matrix (Fin M) (Fin N) ℝ,
      Atilde.rank ≤ (p + 1) ^ 2 ∧
        ∀ i : Fin M, |laplacePotential q z (w i) - (Atilde *ᵥ q) i| < ε := by
  intro l Q p
  have ha : 0 < l * Real.sqrt 3 / 2 :=
    div_pos (mul_pos B1.side_pos (Real.sqrt_pos.mpr (by norm_num))) zero_lt_two
  have har : l * Real.sqrt 3 / 2 < 3 * l / 2 := by
    have hsq : Real.sqrt 3 < 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith [B1.side_pos]
  have hz_ball : ∀ j : Fin N, z j ∈ Metric.closedBall B1.center (l * Real.sqrt 3 / 2) := fun j ↦
    Metric.mem_closedBall.mpr (B1.dist_center_le (hz j))
  have hw_dist : ∀ i : Fin M, 3 * l / 2 ≤ dist (w i) B1.center := fun i ↦ by
    refine cube_proj_dist_ge (hsep.trans (le_csInf ?_ ?_))
    · exact ⟨dist (w i) B1.origin, w i, rfl, B1.origin, B1.origin_mem_toSet, rfl⟩
    · rintro d ⟨_, rfl, y, hy, rfl⟩
      rw [dist_comm]
      exact csInf_le ⟨0, fun _ ⟨_, _, _, _, h⟩ ↦ h ▸ dist_nonneg⟩
        ⟨y, hy, w i, hw i, rfl⟩
  exact ⟨multipoleU B1.center w p * multipoleV B1.center z p,
    laplace_multipole_rank_approx q z w B1.center ha har hε hz_ball hw_dist le_rfl⟩

/-- **Theorem 1 (`\label{tm:ranks3D}`), Case (ii)** (vertex-sharing octree neighbors):
for octree subcubes `B1 = B.subcube d c1` and `B2 = B.subcube d c2` with `classify c1 c2 = .vertex`,
side `l = B1.side`, and quasi-uniform charges `z` at depth `L`, there exists `Atilde` with rank
at most `C₀ + L * (p + 1)^2` and error `< ε`, where
`p = multipoleOrder (2^L * Q) (l * √19 / 4) (3 * l * √3 / 4) ε`. -/
theorem tm_ranks3D_case_ii {M N d L C₀ : ℕ} (B : Cube3D) (c1 c2 : OctreeCoord d)
    (hcl : classify c1 c2 = .vertex) {q : Fin N → ℝ}
    {z : Fin N → EuclideanSpace ℝ (Fin 3)} {w : Fin M → EuclideanSpace ℝ (Fin 3)}
    (hz : IsQuasiUniformInCube (B.subcube d c1) L C₀ z)
    (hw : ∀ i : Fin M, w i ∈ (B.subcube d c2).toSet) {ε : ℝ} (hε : 0 < ε) :
    let l := (B.subcube d c1).side
    let Q := ∑ j : Fin N, |q j|
    let p := multipoleOrder (2 ^ L * Q) (l * Real.sqrt 19 / 4) (3 * l * Real.sqrt 3 / 4) ε
    ∃ Atilde : Matrix (Fin M) (Fin N) ℝ,
      Atilde.rank ≤ C₀ + L * (p + 1) ^ 2 ∧
        ∀ i : Fin M, |laplacePotential q z (w i) - (Atilde *ᵥ q) i| < ε := by
  intro l Q p
  set B1 := B.subcube d c1
  have hl_pos : 0 < l := B1.side_pos
  obtain ⟨σ, s, v, ⟨hs, hv⟩, hyB2⟩ := cubeIso_vertex_setup (B := B) hcl
  refine cubeIso_reduce_rank_approx hz hs hv fun hz' ↦ ?_
  set z' : Fin N → EuclideanSpace ℝ (Fin 3) := fun j ↦ cubeIso σ s v (z j)
  set w' : Fin M → EuclideanSpace ℝ (Fin 3) := fun i ↦ cubeIso σ s v (w i)
  have hw' : ∀ i : Fin M, ∀ e : Fin 3, l ≤ w' i e ∧ w' i e ≤ 2 * l := fun i ↦ hyB2 (w i) (hw i)
  let P : ∀ k : ℕ, OctreeCoord k → Prop := fun k a ↦ ∀ e : Fin 3, (a e).val = 2 ^ k - 1
  have P0 : ∀ a : OctreeCoord 0, P 0 a := fun a e ↦ by
    have := (a e).isLt; simp only [pow_zero] at this ⊢; omega
  have Pdown : ∀ k (a : OctreeCoord (k + 1)), P (k + 1) a → P k (parentCoord a) := by
    intro k a ha e
    have hae := ha e
    have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    simp only [parentCoord_apply, hae, pow_succ']; omega
  let cell : Fin N → OctreeCoord L := fun j ↦ octreeCell (canonCube l hl_pos) L (z' j)
  obtain ⟨hpart, hdisjR, hdisjB⟩ := level_switch_partition P P0 Pdown cell
  let Srem : Finset (Fin N) := Finset.univ.filter (fun j ↦ P L (cell j))
  let Slvl : Fin L → Finset (Fin N) := fun k ↦ Finset.univ.filter (fun j ↦
    P k.val (ancCoord k.val k.isLt.le (cell j)) ∧
      ¬ P (k.val + 1) (ancCoord (k.val + 1) k.isLt (cell j)))
  have hSrem_card : Srem.card ≤ C₀ := by
    let ctop : Fin 1 → OctreeCoord L := fun _ _ ↦
      ⟨2 ^ L - 1, Nat.sub_lt (Nat.one_le_pow L 2 (by decide)) zero_lt_one⟩
    have hS : ∀ j ∈ Srem, ∃ b : Fin 1, cell j = ctop b := fun j hj ↦ by
      simp only [Srem, Finset.mem_filter, Finset.mem_univ, true_and, P] at hj
      exact ⟨0, funext fun e ↦ Fin.ext (hj e)⟩
    simpa only [Fintype.card_fin, mul_one] using
      card_filter_exists_octreeCell_le hz' ctop Srem hS
  let centerK : Fin L → EuclideanSpace ℝ (Fin 3) := fun k ↦
    WithLp.toLp 2 (fun _ ↦ l - 3 * l / 2 ^ (k.val + 2))
  let aK : Fin L → ℝ := fun k ↦ l * Real.sqrt 19 / 2 ^ (k.val + 2)
  let rK : Fin L → ℝ := fun k ↦ 3 * l * Real.sqrt 3 / 2 ^ (k.val + 2)
  have hsq19_27 : Real.sqrt 19 < 3 * Real.sqrt 3 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [Real.sq_sqrt (by norm_num), mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have haK_pos : ∀ k : Fin L, 0 < aK k := fun k ↦ by dsimp [aK]; positivity
  have harK : ∀ k : Fin L, aK k < rK k := fun k ↦
    div_lt_div_of_pos_right (by nlinarith [hl_pos]) (by positivity)
  have hz_ball : ∀ k : Fin L, ∀ j ∈ Slvl k, z' j ∈ Metric.closedBall (centerK k) (aK k) := by
    intro k j hj
    simp only [Slvl, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hnotP := hj.2
    simp only [P, not_forall] at hnotP
    obtain ⟨e₀, he₀⟩ := hnotP
    have hlt_e0 : (ancCoord (k.val + 1) k.isLt (cell j) e₀).val + 1 ≤ 2 ^ (k.val + 1) - 1 := by
      have := (ancCoord (k.val + 1) k.isLt (cell j) e₀).isLt; omega
    have h2k : (0 : ℝ) < 2 ^ k.val := by positivity
    have hpow2 : (2 : ℝ) ^ (k.val + 2) = 4 * (2 : ℝ) ^ k.val := by rw [pow_add]; norm_num; ring
    have hpow1 : (2 : ℝ) ^ (k.val + 1) = 2 * (2 : ℝ) ^ k.val := by rw [pow_succ]; ring
    have hc_all : ∀ e : Fin 3, l - l / 2 ^ k.val ≤ z' j e ∧ z' j e ≤ l := fun e ↦ by
      have he := ancCoord_subcube_bounds k.isLt.le (hz'.1 j) e
      have hkval : (ancCoord k.val k.isLt.le (cell j) e).val = 2 ^ k.val - 1 := hj.1 e
      dsimp only [cell] at hkval
      simp only [canonCube_origin, canonCube_side, PiLp.zero_apply, zero_add] at he
      rw [hkval] at he
      have hp1 : 1 ≤ 2 ^ k.val := Nat.one_le_pow k.val 2 (by decide)
      have hcast : ((2 ^ k.val - 1 : ℕ) : ℝ) = (2 : ℝ) ^ k.val - 1 := by
        rw [Nat.cast_sub hp1]; push_cast; rfl
      rw [hcast] at he
      have hmul : ((2 : ℝ) ^ k.val) * (l / 2 ^ k.val) = l := by field_simp
      constructor <;> linarith
    have he0_le : z' j e₀ ≤ l - l / 2 ^ (k.val + 1) := by
      have he := ancCoord_subcube_bounds (k := k.val + 1) k.isLt (hz'.1 j) e₀
      simp only [canonCube_origin, canonCube_side, PiLp.zero_apply, zero_add] at he
      have hle_r : ((ancCoord (k.val + 1) k.isLt (cell j) e₀).val : ℝ) + 1 ≤
          (2 : ℝ) ^ (k.val + 1) - 1 := by
        have hp1 : 1 ≤ 2 ^ (k.val + 1) := Nat.one_le_pow (k.val + 1) 2 (by decide)
        have hcast : ((2 ^ (k.val + 1) - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (k.val + 1) - 1 := by
          rw [Nat.cast_sub hp1]; push_cast; rfl
        rw [← hcast]; exact_mod_cast hlt_e0
      dsimp only [cell] at hle_r
      have hmul : ((2 : ℝ) ^ (k.val + 1)) * (l / 2 ^ (k.val + 1)) = l := by field_simp
      nlinarith [div_pos hl_pos (by positivity : (0 : ℝ) < 2 ^ (k.val + 1))]
    set δ : ℝ := l / 2 ^ (k.val + 2)
    have h3 : 3 * l / 2 ^ (k.val + 2) = 3 * δ := by simp only [δ, mul_div_assoc]
    have h4 : l / 2 ^ k.val = 4 * δ := by dsimp only [δ]; rw [hpow2]; field_simp
    have h2 : l / 2 ^ (k.val + 1) = 2 * δ := by
      dsimp only [δ]; rw [hpow2, hpow1]; field_simp; norm_num
    have hsq_e : ∀ e : Fin 3, (z' j e - centerK k e) ^ 2 ≤ (3 * l / 2 ^ (k.val + 2)) ^ 2 :=
      fun e ↦ by
        have hce := hc_all e
        have hck : centerK k e = l - 3 * l / 2 ^ (k.val + 2) := rfl
        rw [hck, h3]; rw [h4] at hce
        exact sq_le_sq' (by linarith [hce.1]) (by linarith [hce.2])
    have hsq_e0 : (z' j e₀ - centerK k e₀) ^ 2 ≤ (l / 2 ^ (k.val + 2)) ^ 2 := by
      have hce0 := hc_all e₀
      have hck : centerK k e₀ = l - 3 * l / 2 ^ (k.val + 2) := rfl
      rw [hck, h3]; rw [h4] at hce0; rw [h2] at he0_le
      exact sq_le_sq' (by linarith [hce0.1]) (by linarith [he0_le])
    have hsum_sq : ∑ e : Fin 3, (z' j e - centerK k e) ^ 2 ≤ aK k ^ 2 := by
      have hsplit := (Finset.add_sum_erase Finset.univ (fun e ↦ (z' j e - centerK k e) ^ 2)
        (Finset.mem_univ e₀)).symm
      have hrest : ∑ e ∈ Finset.univ.erase e₀, (z' j e - centerK k e) ^ 2 ≤
          2 * (3 * l / 2 ^ (k.val + 2)) ^ 2 := by
        calc ∑ e ∈ Finset.univ.erase e₀, (z' j e - centerK k e) ^ 2
            ≤ ∑ _e ∈ Finset.univ.erase e₀, (3 * l / 2 ^ (k.val + 2)) ^ 2 :=
              Finset.sum_le_sum (fun e _ ↦ hsq_e e)
          _ = 2 * (3 * l / 2 ^ (k.val + 2)) ^ 2 := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ e₀), Finset.card_fin]
              norm_num
      have hrhs : (l / 2 ^ (k.val + 2)) ^ 2 + 2 * (3 * l / 2 ^ (k.val + 2)) ^ 2 = aK k ^ 2 := by
        dsimp [aK]
        rw [div_pow, div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
        ring
      linarith
    rw [Metric.mem_closedBall, EuclideanSpace.dist_eq]
    refine Real.sqrt_le_iff.mpr ⟨(haK_pos k).le, ?_⟩
    simpa only [Real.dist_eq, sq_abs] using hsum_sq
  have hw_dist : ∀ k : Fin L, ∀ i : Fin M, rK k ≤ dist (w' i) (centerK k) := by
    intro k i
    rw [EuclideanSpace.dist_eq]
    refine Real.le_sqrt_of_sq_le ?_
    have hcoord : ∀ e : Fin 3, (3 * l / 2 ^ (k.val + 2)) ^ 2 ≤ dist (w' i e) (centerK k e) ^ 2 := by
      intro e
      have hwe := (hw' i e).1
      have hck : centerK k e = l - 3 * l / 2 ^ (k.val + 2) := rfl
      rw [Real.dist_eq, hck, sq_abs]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h3 : rK k ^ 2 = ∑ _e : Fin 3, (3 * l / 2 ^ (k.val + 2)) ^ 2 := by
      dsimp [rK]; rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, div_pow, mul_pow,
        mul_pow, Real.sq_sqrt (by norm_num)]; ring
    rw [h3]
    exact Finset.sum_le_sum (fun e _ ↦ hcoord e)
  have hord : ∀ k : Fin L, multipoleOrder Q (aK k) (rK k) (2 ^ k.val * (ε / 2 ^ L)) ≤ p := by
    intro k
    have haK_eq : aK k = (l * Real.sqrt 19 / 4) / (2 : ℝ) ^ k.val := by
      dsimp [aK]; rw [pow_add]; norm_num; ring
    have hrK_eq : rK k = (3 * l * Real.sqrt 3 / 4) / (2 : ℝ) ^ k.val := by
      dsimp [rK]; rw [pow_add]; norm_num; ring
    rw [haK_eq, hrK_eq,
      multipoleOrder_rescaled (by positivity) (by positivity) (by nlinarith [hl_pos, hsq19_27]) hε]
  let A : Matrix (Fin M) (Fin N) ℝ := kernelBlock (fun r ↦ r⁻¹) w' z'
  let Bblk : Fin L → Matrix (Fin M) (Fin N) ℝ := fun k ↦
    multipoleBlockMatrix (centerK k) w' z' (Slvl k) p
  let epsBlk : Fin L → ℝ := fun k ↦ 2 ^ k.val * (ε / 2 ^ L)
  have heps_sum : ∑ k : Fin L, epsBlk k ≤ ε := by
    dsimp [epsBlk]
    rw [← Finset.sum_mul, sum_geom_two_eq L]
    have h2L : (0 : ℝ) < 2 ^ L := pow_pos zero_lt_two L
    calc ((2 : ℝ) ^ L - 1) * (ε / 2 ^ L) ≤ (2 : ℝ) ^ L * (ε / 2 ^ L) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hε.le h2L.le)
      _ = ε := mul_div_cancel₀ ε h2L.ne'
  have herr : ∀ k ∈ (Finset.univ : Finset (Fin L)), ∀ i : Fin M,
      |(∑ j ∈ Slvl k, A i j * q j) - (Bblk k *ᵥ q) i| < epsBlk k := fun k _ i ↦ by
    have hsum_eq : ∑ j ∈ Slvl k, A i j * q j = ∑ j ∈ Slvl k, q j * (dist (w' i) (z' j))⁻¹ :=
      Finset.sum_congr rfl fun j _ ↦ by simp [A, mul_comm]
    rw [hsum_eq]
    exact multipoleBlockMatrix_error q z' w' (Slvl k) (centerK k) (haK_pos k) (harK k)
      (mul_pos (by positivity) (div_pos hε (pow_pos zero_lt_two L))) (hz_ball k) (hw_dist k)
      (hord k) i
  obtain ⟨hrank, hbound⟩ := rank_decomp_error A q Srem Finset.univ Slvl Bblk hpart hdisjR hdisjB
    ε epsBlk herr heps_sum hε
  refine ⟨exactBlockMatrix A Srem + ∑ k : Fin L, Bblk k, ?_, ?_⟩
  · have hblk_rank : ∑ k : Fin L, (Bblk k).rank ≤ L * (p + 1) ^ 2 := by
      calc ∑ k : Fin L, (Bblk k).rank
          ≤ ∑ _k : Fin L, (p + 1) ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ rank_multipoleBlockMatrix_le _ _ _ _ _
        _ = L * (p + 1) ^ 2 := by simp
    exact hrank.trans (Nat.add_le_add hSrem_card hblk_rank)
  · intro i
    have hk : (A *ᵥ q) i = laplacePotential q z' (w' i) := kernelBlock_laplace_mulVec q w' z' i
    simpa only [hk] using hbound i

/-- **Theorem 1 (`\label{tm:ranks3D}`), Case (iii)** (edge-sharing octree neighbors):
for octree subcubes `B1 = B.subcube d c1` and `B2 = B.subcube d c2` with `classify c1 c2 = .edge`,
side `l = B1.side`, and quasi-uniform charges `z` at depth `L`, there exists `Atilde` with rank
at most `C₀ * 2^L + (2^L - 1) * (p + 1)^2` and error `< ε`, where
`p = multipoleOrder (4^L * Q) (l * √(7/8)) (3 * l / (2 * √2)) ε`. -/
theorem tm_ranks3D_case_iii {M N d L C₀ : ℕ} (B : Cube3D) (c1 c2 : OctreeCoord d)
    (hcl : classify c1 c2 = .edge) {q : Fin N → ℝ}
    {z : Fin N → EuclideanSpace ℝ (Fin 3)} {w : Fin M → EuclideanSpace ℝ (Fin 3)}
    (hz : IsQuasiUniformInCube (B.subcube d c1) L C₀ z)
    (hw : ∀ i : Fin M, w i ∈ (B.subcube d c2).toSet) {ε : ℝ} (hε : 0 < ε) :
    let l := (B.subcube d c1).side
    let Q := ∑ j : Fin N, |q j|
    let p := multipoleOrder (4 ^ L * Q) (l * Real.sqrt (7 / 8)) (3 * l / (2 * Real.sqrt 2)) ε
    ∃ Atilde : Matrix (Fin M) (Fin N) ℝ,
      Atilde.rank ≤ C₀ * 2 ^ L + (2 ^ L - 1) * (p + 1) ^ 2 ∧
        ∀ i : Fin M, |laplacePotential q z (w i) - (Atilde *ᵥ q) i| < ε := by
  intro l Q p
  set B1 := B.subcube d c1
  have hl_pos : 0 < l := B1.side_pos
  obtain ⟨σ, s, v, ⟨hs, hv⟩, hyB2⟩ := cubeIso_edge_setup (B := B) hcl
  refine cubeIso_reduce_rank_approx hz hs hv fun hz' ↦ ?_
  set z' : Fin N → EuclideanSpace ℝ (Fin 3) := fun j ↦ cubeIso σ s v (z j)
  set w' : Fin M → EuclideanSpace ℝ (Fin 3) := fun i ↦ cubeIso σ s v (w i)
  have hw' : ∀ i : Fin M,
      (l ≤ w' i 0 ∧ w' i 0 ≤ 2 * l) ∧ (l ≤ w' i 1 ∧ w' i 1 ≤ 2 * l) ∧
        (0 ≤ w' i 2 ∧ w' i 2 ≤ l) := fun i ↦ hyB2 (w i) (hw i)
  let P : ∀ k : ℕ, OctreeCoord k → Prop :=
    fun k a ↦ (a 0).val = 2 ^ k - 1 ∧ (a 1).val = 2 ^ k - 1
  have P0 : ∀ a : OctreeCoord 0, P 0 a := fun a ↦ by
    have h0 := (a 0).isLt; have h1 := (a 1).isLt; simp only [pow_zero] at h0 h1 ⊢; omega
  have Pdown : ∀ k (a : OctreeCoord (k + 1)), P (k + 1) a → P k (parentCoord a) := by
    intro k a ⟨ha0, ha1⟩
    have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    simp only [P, parentCoord_apply, ha0, ha1, pow_succ']; omega
  let cell : Fin N → OctreeCoord L := fun j ↦ octreeCell (canonCube l hl_pos) L (z' j)
  obtain ⟨hpart0, hdisjR0, hdisjB0⟩ := level_switch_partition P P0 Pdown cell
  let Srem : Finset (Fin N) := Finset.univ.filter (fun j ↦ P L (cell j))
  let Slvl : Fin L → Finset (Fin N) := fun k ↦ Finset.univ.filter (fun j ↦
    P k.val (ancCoord k.val k.isLt.le (cell j)) ∧
      ¬ P (k.val + 1) (ancCoord (k.val + 1) k.isLt (cell j)))
  have hSrem_card : Srem.card ≤ C₀ * 2 ^ L := by
    let ctop : Fin (2 ^ L) → OctreeCoord L := fun b d ↦
      if d = 2 then b else ⟨2 ^ L - 1, Nat.sub_lt (Nat.one_le_pow L 2 (by decide)) zero_lt_one⟩
    have hS : ∀ j ∈ Srem, ∃ b : Fin (2 ^ L), cell j = ctop b := fun j hj ↦ by
      simp only [Srem, Finset.mem_filter, Finset.mem_univ, true_and, P] at hj
      refine ⟨cell j 2, funext fun e ↦ Fin.ext ?_⟩
      fin_cases e
      · exact hj.1
      · exact hj.2
      · rfl
    simpa only [Fintype.card_fin] using card_filter_exists_octreeCell_le hz' ctop Srem hS
  let BlkIdx := (k : Fin L) × Fin (2 ^ k.val)
  let Sblk : BlkIdx → Finset (Fin N) := fun kb ↦
    (Slvl kb.1).filter (fun j ↦ ancCoord kb.1.val kb.1.isLt.le (cell j) 2 = kb.2)
  have hbiU : Finset.univ.biUnion Sblk = Finset.univ.biUnion Slvl := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Sblk, Finset.mem_filter]
    constructor
    · rintro ⟨⟨k, b⟩, hj, _⟩; exact ⟨k, hj⟩
    · rintro ⟨k, hj⟩
      exact ⟨⟨k, ancCoord k.val k.isLt.le (cell j) 2⟩, hj, rfl⟩
  have hpart : Srem ∪ Finset.univ.biUnion Sblk = Finset.univ := by rw [hbiU]; exact hpart0
  have hdisjR : Disjoint Srem (Finset.univ.biUnion Sblk) := by rw [hbiU]; exact hdisjR0
  have hdisjB : Set.PairwiseDisjoint (Finset.univ : Finset BlkIdx) Sblk := by
    rintro ⟨k₁, b₁⟩ _ ⟨k₂, b₂⟩ _ hne
    change Disjoint (Sblk ⟨k₁, b₁⟩) (Sblk ⟨k₂, b₂⟩)
    by_cases hk : k₁ = k₂
    · subst hk
      have hb : b₁ ≠ b₂ := fun h ↦ hne (by subst h; rfl)
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Sblk, Finset.mem_filter] at hj1 hj2
      exact hb (hj1.2.symm.trans hj2.2)
    · exact (hdisjB0 (Finset.mem_univ k₁) (Finset.mem_univ k₂) hk).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  let centerKB : BlkIdx → EuclideanSpace ℝ (Fin 3) := fun kb ↦
    WithLp.toLp 2 ![l - 3 * l / 2 ^ (kb.1.val + 2), l - 3 * l / 2 ^ (kb.1.val + 2),
      ((kb.2.val : ℝ) + 1 / 2) * (l / 2 ^ kb.1.val)]
  let aK : Fin L → ℝ := fun k ↦ l * Real.sqrt (7 / 8) / 2 ^ k.val
  let rK : Fin L → ℝ := fun k ↦ 3 * l / (2 ^ (k.val + 1) * Real.sqrt 2)
  have hsq7_9 : Real.sqrt (7 / 8) < 3 / (2 * Real.sqrt 2) := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [Real.sq_sqrt (by norm_num), div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have haK_pos : ∀ k : Fin L, 0 < aK k := fun k ↦ by dsimp [aK]; positivity
  have harK : ∀ k : Fin L, aK k < rK k := fun k ↦ by
    dsimp [aK, rK]
    have hmul := mul_lt_mul_of_pos_left hsq7_9
      (div_pos hl_pos (by positivity : (0 : ℝ) < 2 ^ k.val))
    have h1 : l / 2 ^ k.val * Real.sqrt (7 / 8) = l * Real.sqrt (7 / 8) / 2 ^ k.val := by ring
    have h2 : l / 2 ^ k.val * (3 / (2 * Real.sqrt 2)) =
        3 * l / (2 ^ (k.val + 1) * Real.sqrt 2) := by
      rw [pow_succ']; ring
    linarith
  have hz_ball : ∀ kb : BlkIdx, ∀ j ∈ Sblk kb,
      z' j ∈ Metric.closedBall (centerKB kb) (aK kb.1) := by
    rintro ⟨k, b⟩ j hj
    simp only [Sblk, Slvl, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rcases hj with ⟨⟨hPk, hnPk1⟩, hb2⟩
    have hpow2 : (2 : ℝ) ^ (k.val + 2) = 4 * (2 : ℝ) ^ k.val := by rw [pow_add]; norm_num; ring
    have hpow1 : (2 : ℝ) ^ (k.val + 1) = 2 * (2 : ℝ) ^ k.val := by rw [pow_succ]; ring
    set δ : ℝ := l / 2 ^ (k.val + 2)
    have h2δ : l / 2 ^ (k.val + 1) = 2 * δ := by
      dsimp only [δ]; rw [hpow2, hpow1]; field_simp; norm_num
    have h4δ : l / 2 ^ k.val = 4 * δ := by dsimp only [δ]; rw [hpow2]; field_simp
    have h3δ : 3 * l / 2 ^ (k.val + 2) = 3 * δ := by simp only [δ, mul_div_assoc]
    have hc01 : ∀ e : Fin 3, e = 0 ∨ e = 1 → l - 4 * δ ≤ z' j e ∧ z' j e ≤ l := fun e he ↦ by
      have hbd := ancCoord_subcube_bounds k.isLt.le (hz'.1 j) e
      simp only [canonCube_origin, canonCube_side, PiLp.zero_apply, zero_add] at hbd
      have hval : (ancCoord k.val k.isLt.le (cell j) e).val = 2 ^ k.val - 1 := by
        rcases he with rfl | rfl
        · exact hPk.1
        · exact hPk.2
      dsimp only [cell] at hval
      rw [hval] at hbd
      have hp1 : 1 ≤ 2 ^ k.val := Nat.one_le_pow k.val 2 (by decide)
      have hcast : ((2 ^ k.val - 1 : ℕ) : ℝ) = (2 : ℝ) ^ k.val - 1 := by
        rw [Nat.cast_sub hp1]; push_cast; rfl
      rw [hcast] at hbd
      have hmul : ((2 : ℝ) ^ k.val) * (l / 2 ^ k.val) = l := by field_simp
      rw [h4δ] at hbd hmul
      constructor <;> linarith
    have hz2 : ((b.val : ℝ)) * (4 * δ) ≤ z' j 2 ∧ z' j 2 ≤ ((b.val : ℝ) + 1) * (4 * δ) := by
      have hbd := ancCoord_subcube_bounds k.isLt.le (hz'.1 j) 2
      simp only [canonCube_origin, canonCube_side, PiLp.zero_apply, zero_add] at hbd
      dsimp only [cell] at hb2
      rw [hb2] at hbd
      rwa [h4δ] at hbd
    have hex_le : ∃ e₀ : Fin 3, (e₀ = 0 ∨ e₀ = 1) ∧ z' j e₀ ≤ l - 2 * δ := by
      have hne : (ancCoord (k.val + 1) k.isLt (cell j) 0).val ≠ 2 ^ (k.val + 1) - 1 ∨
          (ancCoord (k.val + 1) k.isLt (cell j) 1).val ≠ 2 ^ (k.val + 1) - 1 := by
        dsimp [P] at hnPk1; tauto
      have hsub_le : ∀ e : Fin 3,
          (ancCoord (k.val + 1) k.isLt (cell j) e).val ≠ 2 ^ (k.val + 1) - 1 →
          z' j e ≤ l - 2 * δ := fun e hne' ↦ by
        have hlt : (ancCoord (k.val + 1) k.isLt (cell j) e).val + 1 ≤ 2 ^ (k.val + 1) - 1 := by
          have := (ancCoord (k.val + 1) k.isLt (cell j) e).isLt; omega
        have he := ancCoord_subcube_bounds (k := k.val + 1) k.isLt (hz'.1 j) e
        simp only [canonCube_origin, canonCube_side, PiLp.zero_apply, zero_add] at he
        have hle_r : ((ancCoord (k.val + 1) k.isLt (cell j) e).val : ℝ) + 1 ≤
            (2 : ℝ) ^ (k.val + 1) - 1 := by
          have hp1 : 1 ≤ 2 ^ (k.val + 1) := Nat.one_le_pow (k.val + 1) 2 (by decide)
          have hcast : ((2 ^ (k.val + 1) - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (k.val + 1) - 1 := by
            rw [Nat.cast_sub hp1]; push_cast; rfl
          rw [← hcast]; exact_mod_cast hlt
        dsimp only [cell] at hle_r
        have hmul : ((2 : ℝ) ^ (k.val + 1)) * (l / 2 ^ (k.val + 1)) = l := by field_simp
        rw [← h2δ]
        nlinarith [div_pos hl_pos (by positivity : (0 : ℝ) < 2 ^ (k.val + 1))]
      rcases hne with h0 | h1
      · exact ⟨0, Or.inl rfl, hsub_le 0 h0⟩
      · exact ⟨1, Or.inr rfl, hsub_le 1 h1⟩
    obtain ⟨e₀, he₀_01, he₀_le⟩ := hex_le
    have h0_9 : (z' j 0 - centerKB ⟨k, b⟩ 0) ^ 2 ≤ (3 * δ) ^ 2 := by
      have hc := hc01 0 (Or.inl rfl)
      have hc0 : centerKB ⟨k, b⟩ 0 = l - 3 * δ := by
        dsimp [centerKB]; rw [h3δ]
      rw [hc0]
      exact sq_le_sq' (by linarith [hc.1]) (by linarith [hc.2])
    have h1_9 : (z' j 1 - centerKB ⟨k, b⟩ 1) ^ 2 ≤ (3 * δ) ^ 2 := by
      have hc := hc01 1 (Or.inr rfl)
      have hc1 : centerKB ⟨k, b⟩ 1 = l - 3 * δ := by
        dsimp [centerKB]; rw [h3δ]
      rw [hc1]
      exact sq_le_sq' (by linarith [hc.1]) (by linarith [hc.2])
    have h2_4 : (z' j 2 - centerKB ⟨k, b⟩ 2) ^ 2 ≤ (2 * δ) ^ 2 := by
      have hc2 : centerKB ⟨k, b⟩ 2 = ((b.val : ℝ) + 1 / 2) * (4 * δ) := by
        dsimp [centerKB]; rw [h4δ]
      rw [hc2]
      exact sq_le_sq' (by linarith [hz2.1]) (by linarith [hz2.2])
    have hsum_sq : ∑ e : Fin 3, (z' j e - centerKB ⟨k, b⟩ e) ^ 2 ≤ aK k ^ 2 := by
      have hrhs : 14 * δ ^ 2 = aK k ^ 2 := by
        dsimp [aK, δ]
        rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num), hpow2]
        ring
      rw [Fin.sum_univ_three, ← hrhs]
      rcases he₀_01 with rfl | rfl
      · have h0_1 : (z' j 0 - centerKB ⟨k, b⟩ 0) ^ 2 ≤ δ ^ 2 := by
          have hc := hc01 0 (Or.inl rfl)
          have hc0 : centerKB ⟨k, b⟩ 0 = l - 3 * δ := by dsimp [centerKB]; rw [h3δ]
          rw [hc0]; exact sq_le_sq' (by linarith [hc.1]) (by linarith [he₀_le])
        nlinarith [sq_nonneg δ]
      · have h1_1 : (z' j 1 - centerKB ⟨k, b⟩ 1) ^ 2 ≤ δ ^ 2 := by
          have hc := hc01 1 (Or.inr rfl)
          have hc1 : centerKB ⟨k, b⟩ 1 = l - 3 * δ := by dsimp [centerKB]; rw [h3δ]
          rw [hc1]; exact sq_le_sq' (by linarith [hc.1]) (by linarith [he₀_le])
        nlinarith [sq_nonneg δ]
    rw [Metric.mem_closedBall, EuclideanSpace.dist_eq]
    refine Real.sqrt_le_iff.mpr ⟨(haK_pos k).le, ?_⟩
    simpa only [Real.dist_eq, sq_abs] using hsum_sq
  have hw_dist : ∀ kb : BlkIdx, ∀ i : Fin M, rK kb.1 ≤ dist (w' i) (centerKB kb) := by
    rintro ⟨k, b⟩ i
    rw [EuclideanSpace.dist_eq]
    refine Real.le_sqrt_of_sq_le ?_
    have hw0 := (hw' i).1.1
    have hw1 := (hw' i).2.1.1
    have hc0 : centerKB ⟨k, b⟩ 0 = l - 3 * l / 2 ^ (k.val + 2) := rfl
    have hc1 : centerKB ⟨k, b⟩ 1 = l - 3 * l / 2 ^ (k.val + 2) := rfl
    have hsq0 : (3 * l / 2 ^ (k.val + 2)) ^ 2 ≤ dist (w' i 0) (centerKB ⟨k, b⟩ 0) ^ 2 := by
      rw [Real.dist_eq, hc0, sq_abs]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hsq1 : (3 * l / 2 ^ (k.val + 2)) ^ 2 ≤ dist (w' i 1) (centerKB ⟨k, b⟩ 1) ^ 2 := by
      rw [Real.dist_eq, hc1, sq_abs]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : rK k ^ 2 = 2 * (3 * l / 2 ^ (k.val + 2)) ^ 2 := by
      dsimp [rK]
      rw [div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
        show (2 : ℝ) ^ (k.val + 2) = 2 * (2 : ℝ) ^ (k.val + 1) by rw [pow_succ']]
      ring
    rw [Fin.sum_univ_three, h2]
    linarith [sq_nonneg (dist (w' i 2) (centerKB ⟨k, b⟩ 2))]
  have hord : ∀ k : Fin L, multipoleOrder Q (aK k) (rK k) (2 ^ k.val * (ε / 4 ^ L)) ≤ p := by
    intro k
    have haK_eq : aK k = (l * Real.sqrt (7 / 8)) / (2 : ℝ) ^ k.val := rfl
    have hrK_eq : rK k = (3 * l / (2 * Real.sqrt 2)) / (2 : ℝ) ^ k.val := by
      dsimp [rK]; rw [pow_succ']; ring
    have har0 : l * Real.sqrt (7 / 8) < 3 * l / (2 * Real.sqrt 2) := by
      have hmul := mul_lt_mul_of_pos_left hsq7_9 hl_pos
      simpa only [show l * (3 / (2 * Real.sqrt 2)) = 3 * l / (2 * Real.sqrt 2) by ring] using hmul
    rw [haK_eq, hrK_eq, multipoleOrder_rescaled (by positivity) (by positivity) har0 hε]
  let A : Matrix (Fin M) (Fin N) ℝ := kernelBlock (fun r ↦ r⁻¹) w' z'
  let Bblk : BlkIdx → Matrix (Fin M) (Fin N) ℝ := fun kb ↦
    multipoleBlockMatrix (centerKB kb) w' z' (Sblk kb) p
  let epsBlk : BlkIdx → ℝ := fun kb ↦ 2 ^ kb.1.val * (ε / 4 ^ L)
  have heps_sum : ∑ kb : BlkIdx, epsBlk kb ≤ ε := by
    have hsum1 : ∑ kb : BlkIdx, epsBlk kb = (∑ k : Fin L, (4 : ℝ) ^ k.val) * (ε / 4 ^ L) := by
      rw [Fintype.sum_sigma]
      simp only [epsBlk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]; norm_num
    have hgeom : (∑ k : Fin L, (4 : ℝ) ^ k.val) = ((4 : ℝ) ^ L - 1) / 3 := by
      have h := mul_sum_fin_pow 4 L; linarith
    rw [hsum1, hgeom]
    have h4L : (0 : ℝ) < 4 ^ L := pow_pos (by norm_num) L
    calc (((4 : ℝ) ^ L - 1) / 3) * (ε / 4 ^ L) ≤ (4 : ℝ) ^ L * (ε / 4 ^ L) := by
          refine mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hε.le h4L.le)
      _ = ε := mul_div_cancel₀ ε h4L.ne'
  have herr : ∀ kb ∈ (Finset.univ : Finset BlkIdx), ∀ i : Fin M,
      |(∑ j ∈ Sblk kb, A i j * q j) - (Bblk kb *ᵥ q) i| < epsBlk kb := fun kb _ i ↦ by
    have hsum_eq : ∑ j ∈ Sblk kb, A i j * q j = ∑ j ∈ Sblk kb, q j * (dist (w' i) (z' j))⁻¹ :=
      Finset.sum_congr rfl fun j _ ↦ by simp [A, mul_comm]
    rw [hsum_eq]
    exact multipoleBlockMatrix_error q z' w' (Sblk kb) (centerKB kb) (haK_pos kb.1) (harK kb.1)
      (mul_pos (by positivity) (div_pos hε (pow_pos (by norm_num) L))) (hz_ball kb) (hw_dist kb)
      (hord kb.1) i
  obtain ⟨hrank, hbound⟩ := rank_decomp_error A q Srem Finset.univ Sblk Bblk hpart hdisjR hdisjB
    ε epsBlk herr heps_sum hε
  refine ⟨exactBlockMatrix A Srem + ∑ kb : BlkIdx, Bblk kb, ?_, ?_⟩
  · have hcard : Fintype.card BlkIdx = 2 ^ L - 1 := by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin]
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ 2 ^ k)]
      clear * -
      induction L with
      | zero => simp
      | succ L ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        have hp : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
        omega
    have hblk_rank : ∑ kb : BlkIdx, (Bblk kb).rank ≤ (2 ^ L - 1) * (p + 1) ^ 2 := by
      calc ∑ kb : BlkIdx, (Bblk kb).rank
          ≤ ∑ _kb : BlkIdx, (p + 1) ^ 2 :=
            Finset.sum_le_sum fun kb _ ↦ rank_multipoleBlockMatrix_le _ _ _ _ _
        _ = (2 ^ L - 1) * (p + 1) ^ 2 := by rw [Finset.sum_const, Finset.card_univ, hcard]; ring
    exact hrank.trans (Nat.add_le_add hSrem_card hblk_rank)
  · intro i
    have hk : (A *ᵥ q) i = laplacePotential q z' (w' i) := kernelBlock_laplace_mulVec q w' z' i
    simpa only [hk] using hbound i

/-- **Theorem 1 (`\label{tm:ranks3D}`), Case (iv)** (face-sharing octree neighbors):
for octree subcubes `B1 = B.subcube d c1` and `B2 = B.subcube d c2` with `classify c1 c2 = .face`,
side `l = B1.side`, and quasi-uniform charges `z` at depth `L`, there exists `Atilde` with rank
at most `C₀ * 4^L + (∑ k : Fin L, 4^(k.val + 1)) * (p + 1)^2` and error `< ε`, where
`p = multipoleOrder (8^L * Q) (l * √3 / 4) (3 * l / 4) ε`. -/
theorem tm_ranks3D_case_iv {M N d L C₀ : ℕ} (B : Cube3D) (c1 c2 : OctreeCoord d)
    (hcl : classify c1 c2 = .face) {q : Fin N → ℝ}
    {z : Fin N → EuclideanSpace ℝ (Fin 3)} {w : Fin M → EuclideanSpace ℝ (Fin 3)}
    (hz : IsQuasiUniformInCube (B.subcube d c1) L C₀ z)
    (hw : ∀ i : Fin M, w i ∈ (B.subcube d c2).toSet) {ε : ℝ} (hε : 0 < ε) :
    let l := (B.subcube d c1).side
    let Q := ∑ j : Fin N, |q j|
    let p := multipoleOrder (8 ^ L * Q) (l * Real.sqrt 3 / 4) (3 * l / 4) ε
    ∃ Atilde : Matrix (Fin M) (Fin N) ℝ,
      Atilde.rank ≤ C₀ * 4 ^ L + (∑ k : Fin L, 4 ^ (k.val + 1)) * (p + 1) ^ 2 ∧
        ∀ i : Fin M, |laplacePotential q z (w i) - (Atilde *ᵥ q) i| < ε := by
  intro l Q p
  set B1 := B.subcube d c1
  have hl_pos : 0 < l := B1.side_pos
  obtain ⟨σ, s, v, ⟨hs, hv⟩, hyB2⟩ := cubeIso_face_setup (B := B) hcl
  refine cubeIso_reduce_rank_approx hz hs hv fun hz' ↦ ?_
  set z' : Fin N → EuclideanSpace ℝ (Fin 3) := fun j ↦ cubeIso σ s v (z j)
  set w' : Fin M → EuclideanSpace ℝ (Fin 3) := fun i ↦ cubeIso σ s v (w i)
  have hw' : ∀ i : Fin M,
      (l ≤ w' i 0 ∧ w' i 0 ≤ 2 * l) ∧ (0 ≤ w' i 1 ∧ w' i 1 ≤ l) ∧
        (0 ≤ w' i 2 ∧ w' i 2 ≤ l) := fun i ↦ hyB2 (w i) (hw i)
  let P : ∀ k : ℕ, OctreeCoord k → Prop := fun k a ↦ (a 0).val = 2 ^ k - 1
  have P0 : ∀ a : OctreeCoord 0, P 0 a := fun a ↦ by
    have h0 := (a 0).isLt; simp only [pow_zero] at h0 ⊢; omega
  have Pdown : ∀ k (a : OctreeCoord (k + 1)), P (k + 1) a → P k (parentCoord a) := by
    intro k a ha
    have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    simp only [P, parentCoord_apply, ha, pow_succ']; omega
  let cell : Fin N → OctreeCoord L := fun j ↦ octreeCell (canonCube l hl_pos) L (z' j)
  obtain ⟨hpart0, hdisjR0, hdisjB0⟩ := level_switch_partition P P0 Pdown cell
  let Srem : Finset (Fin N) := Finset.univ.filter (fun j ↦ P L (cell j))
  let Slvl : Fin L → Finset (Fin N) := fun k ↦ Finset.univ.filter (fun j ↦
    P k.val (ancCoord k.val k.isLt.le (cell j)) ∧
      ¬ P (k.val + 1) (ancCoord (k.val + 1) k.isLt (cell j)))
  have hSrem_card : Srem.card ≤ C₀ * 4 ^ L := by
    let ctop : (Fin (2 ^ L) × Fin (2 ^ L)) → OctreeCoord L := fun b d ↦
      if d = 0 then ⟨2 ^ L - 1, Nat.sub_lt (Nat.one_le_pow L 2 (by decide)) zero_lt_one⟩
      else if d = 1 then b.1 else b.2
    have hS : ∀ j ∈ Srem, ∃ b : Fin (2 ^ L) × Fin (2 ^ L), cell j = ctop b := fun j hj ↦ by
      simp only [Srem, Finset.mem_filter, Finset.mem_univ, true_and, P] at hj
      refine ⟨(cell j 1, cell j 2), funext fun e ↦ Fin.ext ?_⟩
      fin_cases e <;> [exact hj; rfl; rfl]
    have hcard : Fintype.card (Fin (2 ^ L) × Fin (2 ^ L)) = 4 ^ L := by
      rw [Fintype.card_prod, Fintype.card_fin, ← mul_pow]; norm_num
    simpa only [hcard] using card_filter_exists_octreeCell_le hz' ctop Srem hS
  let BlkIdx := (k : Fin L) × (Fin (2 ^ (k.val + 1)) × Fin (2 ^ (k.val + 1)))
  let Sblk : BlkIdx → Finset (Fin N) := fun kb ↦
    (Slvl kb.1).filter (fun j ↦
      ancCoord (kb.1.val + 1) kb.1.isLt (cell j) 1 = kb.2.1 ∧
        ancCoord (kb.1.val + 1) kb.1.isLt (cell j) 2 = kb.2.2)
  have hbiU : Finset.univ.biUnion Sblk = Finset.univ.biUnion Slvl := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Sblk, Finset.mem_filter]
    constructor
    · rintro ⟨⟨k, b⟩, hj, _⟩; exact ⟨k, hj⟩
    · rintro ⟨k, hj⟩
      exact ⟨⟨k, ancCoord (k.val + 1) k.isLt (cell j) 1,
        ancCoord (k.val + 1) k.isLt (cell j) 2⟩, hj, rfl, rfl⟩
  have hpart : Srem ∪ Finset.univ.biUnion Sblk = Finset.univ := by rw [hbiU]; exact hpart0
  have hdisjR : Disjoint Srem (Finset.univ.biUnion Sblk) := by rw [hbiU]; exact hdisjR0
  have hdisjB : Set.PairwiseDisjoint (Finset.univ : Finset BlkIdx) Sblk := by
    rintro ⟨k₁, b₁⟩ _ ⟨k₂, b₂⟩ _ hne
    change Disjoint (Sblk ⟨k₁, b₁⟩) (Sblk ⟨k₂, b₂⟩)
    by_cases hk : k₁ = k₂
    · subst hk
      have hb : b₁ ≠ b₂ := fun h ↦ hne (by subst h; rfl)
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Sblk, Finset.mem_filter] at hj1 hj2
      exact hb (Prod.ext (hj1.2.1.symm.trans hj2.2.1) (hj1.2.2.symm.trans hj2.2.2))
    · exact (hdisjB0 (Finset.mem_univ k₁) (Finset.mem_univ k₂) hk).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  let centerKB : BlkIdx → EuclideanSpace ℝ (Fin 3) := fun kb ↦
    WithLp.toLp 2 ![l - 3 * l / 2 ^ (kb.1.val + 2),
      ((kb.2.1.val : ℝ) + 1 / 2) * (l / 2 ^ (kb.1.val + 1)),
      ((kb.2.2.val : ℝ) + 1 / 2) * (l / 2 ^ (kb.1.val + 1))]
  let aK : Fin L → ℝ := fun k ↦ l * Real.sqrt 3 / 2 ^ (k.val + 2)
  let rK : Fin L → ℝ := fun k ↦ 3 * l / 2 ^ (k.val + 2)
  have hsq3_3 : Real.sqrt 3 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have haK_pos : ∀ k : Fin L, 0 < aK k := fun k ↦ by dsimp [aK]; positivity
  have harK : ∀ k : Fin L, aK k < rK k := fun k ↦
    div_lt_div_of_pos_right (by nlinarith [hl_pos]) (by positivity)
  have hz_ball : ∀ kb : BlkIdx, ∀ j ∈ Sblk kb,
      z' j ∈ Metric.closedBall (centerKB kb) (aK kb.1) := by
    rintro ⟨k, b₁, b₂⟩ j hj
    simp only [Sblk, Slvl, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rcases hj with ⟨⟨hPk, hnPk1⟩, hb1, hb2⟩
    have hpow2 : (2 : ℝ) ^ (k.val + 2) = 2 * (2 : ℝ) ^ (k.val + 1) := by rw [pow_succ]; ring
    set δ : ℝ := l / 2 ^ (k.val + 2)
    have h2δ : l / 2 ^ (k.val + 1) = 2 * δ := by dsimp only [δ]; rw [hpow2]; field_simp
    have h3δ : 3 * l / 2 ^ (k.val + 2) = 3 * δ := by simp only [δ, mul_div_assoc]
    have hanc0_val : (ancCoord (k.val + 1) k.isLt (cell j) 0).val = 2 ^ (k.val + 1) - 2 := by
      have hpar := parentCoord_ancCoord k.isLt (cell j)
      have hpar0 : (parentCoord (ancCoord (k.val + 1) k.isLt (cell j)) 0).val = 2 ^ k.val - 1 := by
        rw [hpar]; exact hPk
      simp only [parentCoord_apply] at hpar0
      dsimp only [P] at hnPk1
      have hlt : (ancCoord (k.val + 1) k.isLt (cell j) 0).val < 2 ^ (k.val + 1) :=
        (ancCoord (k.val + 1) k.isLt (cell j) 0).isLt
      have hp : 1 ≤ 2 ^ k.val := Nat.one_le_pow k.val 2 (by decide)
      have hpow_nat : 2 ^ (k.val + 1) = 2 * 2 ^ k.val := pow_succ' 2 k.val
      omega
    have h0_sq : (z' j 0 - centerKB ⟨k, b₁, b₂⟩ 0) ^ 2 ≤ δ ^ 2 := by
      have hbd := ancCoord_subcube_bounds (k := k.val + 1) k.isLt (hz'.1 j) 0
      simp only [canonCube_origin, canonCube_side, PiLp.zero_apply, zero_add] at hbd
      dsimp only [cell] at hanc0_val
      rw [hanc0_val] at hbd
      have hp2 : 2 ≤ 2 ^ (k.val + 1) := by
        have hp : 1 ≤ 2 ^ k.val := Nat.one_le_pow k.val 2 (by decide)
        rw [pow_succ']; omega
      have hcast : ((2 ^ (k.val + 1) - 2 : ℕ) : ℝ) = (2 : ℝ) ^ (k.val + 1) - 2 := by
        rw [Nat.cast_sub hp2]; push_cast; rfl
      rw [hcast] at hbd
      have hmul : ((2 : ℝ) ^ (k.val + 1)) * (l / 2 ^ (k.val + 1)) = l := by field_simp
      have hc0 : centerKB ⟨k, b₁, b₂⟩ 0 = l - 3 * δ := by dsimp [centerKB]; rw [h3δ]
      rw [h2δ] at hbd hmul; rw [hc0]
      exact sq_le_sq' (by linarith [hbd.1]) (by linarith [hbd.2])
    have h1_sq : (z' j 1 - centerKB ⟨k, b₁, b₂⟩ 1) ^ 2 ≤ δ ^ 2 := by
      have hbd := ancCoord_subcube_bounds (k := k.val + 1) k.isLt (hz'.1 j) 1
      simp only [canonCube_origin, canonCube_side, PiLp.zero_apply, zero_add] at hbd
      dsimp only [cell] at hb1
      rw [hb1] at hbd
      have hc1 : centerKB ⟨k, b₁, b₂⟩ 1 = ((b₁.val : ℝ) + 1 / 2) * (2 * δ) := by
        dsimp [centerKB]; rw [h2δ]
      rw [h2δ] at hbd; rw [hc1]
      exact sq_le_sq' (by linarith [hbd.1]) (by linarith [hbd.2])
    have h2_sq : (z' j 2 - centerKB ⟨k, b₁, b₂⟩ 2) ^ 2 ≤ δ ^ 2 := by
      have hbd := ancCoord_subcube_bounds (k := k.val + 1) k.isLt (hz'.1 j) 2
      simp only [canonCube_origin, canonCube_side, PiLp.zero_apply, zero_add] at hbd
      dsimp only [cell] at hb2
      rw [hb2] at hbd
      have hc2 : centerKB ⟨k, b₁, b₂⟩ 2 = ((b₂.val : ℝ) + 1 / 2) * (2 * δ) := by
        dsimp [centerKB]; rw [h2δ]
      rw [h2δ] at hbd; rw [hc2]
      exact sq_le_sq' (by linarith [hbd.1]) (by linarith [hbd.2])
    have hsum_sq : ∑ e : Fin 3, (z' j e - centerKB ⟨k, b₁, b₂⟩ e) ^ 2 ≤ aK k ^ 2 := by
      have hrhs : 3 * δ ^ 2 = aK k ^ 2 := by
        dsimp [aK, δ]; rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
      rw [Fin.sum_univ_three, ← hrhs]
      linarith
    rw [Metric.mem_closedBall, EuclideanSpace.dist_eq]
    refine Real.sqrt_le_iff.mpr ⟨(haK_pos k).le, ?_⟩
    simpa only [Real.dist_eq, sq_abs] using hsum_sq
  have hw_dist : ∀ kb : BlkIdx, ∀ i : Fin M, rK kb.1 ≤ dist (w' i) (centerKB kb) := by
    rintro ⟨k, b₁, b₂⟩ i
    rw [EuclideanSpace.dist_eq]
    refine Real.le_sqrt_of_sq_le ?_
    have hw0 := (hw' i).1.1
    have hc0 : centerKB ⟨k, b₁, b₂⟩ 0 = l - 3 * l / 2 ^ (k.val + 2) := rfl
    have hsq0 : rK k ^ 2 ≤ dist (w' i 0) (centerKB ⟨k, b₁, b₂⟩ 0) ^ 2 := by
      dsimp [rK]; rw [Real.dist_eq, hc0, sq_abs]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    rw [Fin.sum_univ_three]
    linarith [sq_nonneg (dist (w' i 1) (centerKB ⟨k, b₁, b₂⟩ 1)),
      sq_nonneg (dist (w' i 2) (centerKB ⟨k, b₁, b₂⟩ 2))]
  have hord : ∀ k : Fin L, multipoleOrder Q (aK k) (rK k) (2 ^ k.val * (ε / 8 ^ L)) ≤ p := by
    intro k
    have haK_eq : aK k = (l * Real.sqrt 3 / 4) / (2 : ℝ) ^ k.val := by
      dsimp [aK]; rw [pow_add]; norm_num; ring
    have hrK_eq : rK k = (3 * l / 4) / (2 : ℝ) ^ k.val := by
      dsimp [rK]; rw [pow_add]; norm_num; ring
    rw [haK_eq, hrK_eq,
      multipoleOrder_rescaled (by positivity) (by positivity) (by nlinarith [hl_pos, hsq3_3]) hε]
  let A : Matrix (Fin M) (Fin N) ℝ := kernelBlock (fun r ↦ r⁻¹) w' z'
  let Bblk : BlkIdx → Matrix (Fin M) (Fin N) ℝ := fun kb ↦
    multipoleBlockMatrix (centerKB kb) w' z' (Sblk kb) p
  let epsBlk : BlkIdx → ℝ := fun kb ↦ 2 ^ kb.1.val * (ε / 8 ^ L)
  have heps_sum : ∑ kb : BlkIdx, epsBlk kb ≤ ε := by
    have hsum1 : ∑ kb : BlkIdx, epsBlk kb =
        4 * (∑ k : Fin L, (8 : ℝ) ^ k.val) * (ε / 8 ^ L) := by
      rw [Fintype.sum_sigma]
      simp only [epsBlk, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul]
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [pow_succ (2 : ℝ) k.val]
      have h8 : (8 : ℝ) ^ k.val = (2 : ℝ) ^ k.val * (2 : ℝ) ^ k.val * (2 : ℝ) ^ k.val := by
        rw [← mul_pow, ← mul_pow]; norm_num
      rw [h8]; ring
    have hgeom : (∑ k : Fin L, (8 : ℝ) ^ k.val) = ((8 : ℝ) ^ L - 1) / 7 := by
      have h := mul_sum_fin_pow 8 L; linarith
    rw [hsum1, hgeom]
    have h8L : (0 : ℝ) < 8 ^ L := pow_pos (by norm_num) L
    calc 4 * (((8 : ℝ) ^ L - 1) / 7) * (ε / 8 ^ L) ≤ (8 : ℝ) ^ L * (ε / 8 ^ L) := by
          refine mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hε.le h8L.le)
      _ = ε := mul_div_cancel₀ ε h8L.ne'
  have herr : ∀ kb ∈ (Finset.univ : Finset BlkIdx), ∀ i : Fin M,
      |(∑ j ∈ Sblk kb, A i j * q j) - (Bblk kb *ᵥ q) i| < epsBlk kb := fun kb _ i ↦ by
    have hsum_eq : ∑ j ∈ Sblk kb, A i j * q j = ∑ j ∈ Sblk kb, q j * (dist (w' i) (z' j))⁻¹ :=
      Finset.sum_congr rfl fun j _ ↦ by simp [A, mul_comm]
    rw [hsum_eq]
    exact multipoleBlockMatrix_error q z' w' (Sblk kb) (centerKB kb) (haK_pos kb.1) (harK kb.1)
      (mul_pos (by positivity) (div_pos hε (pow_pos (by norm_num) L))) (hz_ball kb) (hw_dist kb)
      (hord kb.1) i
  obtain ⟨hrank, hbound⟩ := rank_decomp_error A q Srem Finset.univ Sblk Bblk hpart hdisjR hdisjB
    ε epsBlk herr heps_sum hε
  refine ⟨exactBlockMatrix A Srem + ∑ kb : BlkIdx, Bblk kb, ?_, ?_⟩
  · have hcard : Fintype.card BlkIdx = ∑ k : Fin L, 4 ^ (k.val + 1) := by
      rw [Fintype.card_sigma]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fintype.card_prod, Fintype.card_fin, ← mul_pow]; norm_num
    have hblk_rank : ∑ kb : BlkIdx, (Bblk kb).rank ≤
        (∑ k : Fin L, 4 ^ (k.val + 1)) * (p + 1) ^ 2 := by
      calc ∑ kb : BlkIdx, (Bblk kb).rank
          ≤ ∑ _kb : BlkIdx, (p + 1) ^ 2 :=
            Finset.sum_le_sum fun kb _ ↦ rank_multipoleBlockMatrix_le _ _ _ _ _
        _ = (∑ k : Fin L, 4 ^ (k.val + 1)) * (p + 1) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, hcard]; ring
    exact hrank.trans (Nat.add_le_add hSrem_card hblk_rank)
  · intro i
    have hk : (A *ᵥ q) i = laplacePotential q z' (w' i) := kernelBlock_laplace_mulVec q w' z' i
    simpa only [hk] using hbound i

end Theorem1Cases

section UnifiedTheorem1

/-- Explicit non-asymptotic rank upper bound matching all four cases of Theorem 1
(`\label{tm:ranks3D}`). -/
noncomputable def tauBound (kind : InteractionKind) (L C₀ : ℕ) (Q l ε : ℝ) : ℕ :=
  match kind with
  | .self => 0
  | .wellSeparated =>
      (multipoleOrder Q (l * Real.sqrt 3 / 2) (3 * l / 2) ε + 1) ^ 2
  | .vertex =>
      C₀ + L * (multipoleOrder (2 ^ L * Q) (l * Real.sqrt 19 / 4) (3 * l * Real.sqrt 3 / 4) ε +
        1) ^ 2
  | .edge =>
      C₀ * 2 ^ L + (2 ^ L - 1) *
        (multipoleOrder (4 ^ L * Q) (l * Real.sqrt (7 / 8)) (3 * l / (2 * Real.sqrt 2)) ε + 1) ^ 2
  | .face =>
      C₀ * 4 ^ L + (∑ k : Fin L, 4 ^ (k.val + 1)) *
        (multipoleOrder (8 ^ L * Q) (l * Real.sqrt 3 / 4) (3 * l / 4) ε + 1) ^ 2

@[simp]
theorem tauBound_wellSeparated (L C₀ : ℕ) (Q l ε : ℝ) :
    tauBound .wellSeparated L C₀ Q l ε =
      (multipoleOrder Q (l * Real.sqrt 3 / 2) (3 * l / 2) ε + 1) ^ 2 := rfl

@[simp]
theorem tauBound_vertex (L C₀ : ℕ) (Q l ε : ℝ) :
    tauBound .vertex L C₀ Q l ε =
      C₀ + L * (multipoleOrder (2 ^ L * Q) (l * Real.sqrt 19 / 4) (3 * l * Real.sqrt 3 / 4) ε +
        1) ^ 2 := rfl

@[simp]
theorem tauBound_edge (L C₀ : ℕ) (Q l ε : ℝ) :
    tauBound .edge L C₀ Q l ε =
      C₀ * 2 ^ L + (2 ^ L - 1) *
        (multipoleOrder (4 ^ L * Q) (l * Real.sqrt (7 / 8)) (3 * l / (2 * Real.sqrt 2)) ε +
          1) ^ 2 := rfl

@[simp]
theorem tauBound_face (L C₀ : ℕ) (Q l ε : ℝ) :
    tauBound .face L C₀ Q l ε =
      C₀ * 4 ^ L + (∑ k : Fin L, 4 ^ (k.val + 1)) *
        (multipoleOrder (8 ^ L * Q) (l * Real.sqrt 3 / 4) (3 * l / 4) ε + 1) ^ 2 := rfl

/-- **Theorem 1 (`\label{tm:ranks3D}`)** (unified across all four distinct-box interaction types,
without requiring `M ≥ N`): for any distinct level-`d` octree subcubes `c1 ≠ c2`, quasi-uniform
charges `z` at depth `L` in `B.subcube d c1`, targets `w` in `B.subcube d c2`, and `ε > 0`, there
exists an approximating matrix `Atilde` of rank at most `tauBound (classify c1 c2) L C₀ Q l ε`
with pointwise potential error `< ε`. -/
theorem tm_ranks3D {M N d L C₀ : ℕ} (B : Cube3D) (c1 c2 : OctreeCoord d) (hne : c1 ≠ c2)
    {q : Fin N → ℝ} {z : Fin N → EuclideanSpace ℝ (Fin 3)}
    {w : Fin M → EuclideanSpace ℝ (Fin 3)}
    (hz : IsQuasiUniformInCube (B.subcube d c1) L C₀ z)
    (hw : ∀ i : Fin M, w i ∈ (B.subcube d c2).toSet) {ε : ℝ} (hε : 0 < ε) :
    let l := (B.subcube d c1).side
    let Q := ∑ j : Fin N, |q j|
    ∃ Atilde : Matrix (Fin M) (Fin N) ℝ,
      Atilde.rank ≤ tauBound (classify c1 c2) L C₀ Q l ε ∧
        ∀ i : Fin M, |laplacePotential q z (w i) - (Atilde *ᵥ q) i| < ε := by
  cases hcl : classify c1 c2
  · exact absurd ((classify_eq_self_iff c1 c2).mp hcl) hne
  · exact tm_ranks3D_case_iv B c1 c2 hcl hz hw hε
  · exact tm_ranks3D_case_iii B c1 c2 hcl hz hw hε
  · exact tm_ranks3D_case_ii B c1 c2 hcl hz hw hε
  · have hsep : (B.subcube d c1).side ≤
        setDist (B.subcube d c1).toSet (B.subcube d c2).toSet := by
      have hws : isWellSeparated c1 c2 := (classify_eq_wellSeparated_iff c1 c2).mp hcl
      simpa only [Cube3D.subcube_side] using B.subcube_side_le_setDist_of_isWellSeparated hws
    exact tm_ranks3D_case_i (B.subcube d c1) (B.subcube d c2) hz.1 hw hsep hε

/-- Concrete 8-charge vertex-sharing non-vacuity witness on `B = [0, 2]^3` (`canonCube 2`):
two depth-`1` subcubes `c1 = (0, 0, 0)` (`[0, 1]^3`) and `c2 = (1, 1, 1)` (`[1, 2]^3`) with one
unit charge inside each of the `8` level-`1` cells of `B.subcube 1 c1` (`L = 1, C₀ = 1, Q = 8`,
`l = 1, ε = 1 / 10`) jointly satisfy all hypotheses of `tm_ranks3D` and have strictly positive
target potential. -/
theorem tm_ranks3D_concrete_witness :
    let B := canonCube 2 (by norm_num)
    let c1 : OctreeCoord 1 := fun _ ↦ 0
    let c2 : OctreeCoord 1 := fun _ ↦ 1
    let idxCoord : Fin 8 → OctreeCoord 1 := fun j e ↦
      ⟨(j.val / 2 ^ e.val) % 2, Nat.mod_lt _ (by decide)⟩
    let q : Fin 8 → ℝ := fun _ ↦ 1
    let z : Fin 8 → EuclideanSpace ℝ (Fin 3) := fun j ↦
      WithLp.toLp 2 (fun e ↦ ((idxCoord j e).val : ℝ) / 2 + 1 / 4)
    let w : Fin 8 → EuclideanSpace ℝ (Fin 3) := fun i ↦
      WithLp.toLp 2 (fun e ↦ 1 + ((idxCoord i e).val : ℝ) / 2 + 1 / 4)
    c1 ≠ c2 ∧ classify c1 c2 = .vertex ∧
      IsQuasiUniformInCube (B.subcube 1 c1) 1 1 z ∧
      (∀ i : Fin 8, w i ∈ (B.subcube 1 c2).toSet) ∧
      (∀ i : Fin 8, 0 < laplacePotential q z (w i)) ∧
      ∃ Atilde : Matrix (Fin 8) (Fin 8) ℝ,
        Atilde.rank ≤ tauBound .vertex 1 1 8 1 (1 / 10) ∧
          ∀ i : Fin 8, |laplacePotential q z (w i) - (Atilde *ᵥ q) i| < 1 / 10 := by
  intro B c1 c2 idxCoord q z w
  have hne : c1 ≠ c2 := fun h ↦ by
    have h0 := congrArg (fun f : OctreeCoord 1 ↦ (f 0).val) h
    simp [c1, c2] at h0
  have hcl : classify c1 c2 = .vertex := by
    rw [classify_eq_vertex_iff_forall]
    intro e
    simp [coordAbsDiff_def, c1, c2]
  have hz_mem : ∀ j : Fin 8, z j ∈ (B.subcube 1 c1).toSet := fun j e ↦ by
    simp only [Cube3D.subcube_origin_apply, Cube3D.subcube_side, canonCube_origin, canonCube_side,
      PiLp.zero_apply, Fin.val_zero, Nat.cast_zero, zero_mul, zero_add, B, c1]
    have hlt : (idxCoord j e).val ≤ 1 := Nat.lt_succ_iff.mp (idxCoord j e).isLt
    have h0 : (0 : ℝ) ≤ (idxCoord j e).val := Nat.cast_nonneg _
    have h1 : ((idxCoord j e).val : ℝ) ≤ 1 := by exact_mod_cast hlt
    change (0 : ℝ) ≤ ((idxCoord j e).val : ℝ) / 2 + 1 / 4 ∧
      ((idxCoord j e).val : ℝ) / 2 + 1 / 4 ≤ 2 / 2 ^ 1
    constructor <;> linarith
  have hcoord_eq : ∀ (c : OctreeCoord 1) (j : Fin 8),
      z j ∈ ((B.subcube 1 c1).subcube 1 c).toSet → idxCoord j = c := fun c j hj ↦ by
    ext e
    have he := hj e
    simp only [Cube3D.subcube_origin_apply, Cube3D.subcube_side, canonCube_origin, canonCube_side,
      PiLp.zero_apply, Fin.val_zero, Nat.cast_zero, zero_mul, zero_add, B, c1] at he
    change ((c e).val : ℝ) * (2 / 2 ^ 1 / 2 ^ 1) ≤ ((idxCoord j e).val : ℝ) / 2 + 1 / 4 ∧
      ((idxCoord j e).val : ℝ) / 2 + 1 / 4 ≤
        ((c e).val : ℝ) * (2 / 2 ^ 1 / 2 ^ 1) + 2 / 2 ^ 1 / 2 ^ 1 at he
    have hpow : (2 : ℝ) / 2 ^ 1 / 2 ^ 1 = 1 / 2 := by norm_num
    rw [hpow] at he
    have hce : (c e).val = 0 ∨ (c e).val = 1 := by have := (c e).isLt; omega
    have hje : (idxCoord j e).val = 0 ∨ (idxCoord j e).val = 1 := by
      have := (idxCoord j e).isLt; omega
    rcases hce with hc0 | hc1 <;> rcases hje with hj0 | hj1
    · rw [hj0, hc0]
    · exfalso; rw [hc0, hj1] at he; norm_num at he
    · exfalso; rw [hc1, hj0] at he; norm_num at he
    · rw [hj1, hc1]
  have hz : IsQuasiUniformInCube (B.subcube 1 c1) 1 1 z := by
    classical
    refine ⟨hz_mem, fun c ↦ ?_⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff_subsingleton]
    refine ⟨fun a b ↦ Subtype.ext (Fin.ext ?_)⟩
    have ha := hcoord_eq c a.1 a.2
    have hb := hcoord_eq c b.1 b.2
    have hab : idxCoord a.1 = idxCoord b.1 := ha.trans hb.symm
    have h0 := congrArg (fun f : OctreeCoord 1 ↦ (f 0).val) hab
    have h1 := congrArg (fun f : OctreeCoord 1 ↦ (f 1).val) hab
    have h2 := congrArg (fun f : OctreeCoord 1 ↦ (f 2).val) hab
    dsimp only [idxCoord] at h0 h1 h2
    have haLt := a.1.isLt
    have hbLt := b.1.isLt
    norm_num at h0 h1 h2
    omega
  have hw : ∀ i : Fin 8, w i ∈ (B.subcube 1 c2).toSet := fun i e ↦ by
    simp only [Cube3D.subcube_origin_apply, Cube3D.subcube_side, canonCube_origin, canonCube_side,
      PiLp.zero_apply, zero_add, B, c2]
    have hlt : (idxCoord i e).val ≤ 1 := Nat.lt_succ_iff.mp (idxCoord i e).isLt
    have h0 : (0 : ℝ) ≤ (idxCoord i e).val := Nat.cast_nonneg _
    have h1 : ((idxCoord i e).val : ℝ) ≤ 1 := by exact_mod_cast hlt
    change ((1 : Fin 2).val : ℝ) * (2 / 2 ^ 1) ≤ 1 + ((idxCoord i e).val : ℝ) / 2 + 1 / 4 ∧
      1 + ((idxCoord i e).val : ℝ) / 2 + 1 / 4 ≤ ((1 : Fin 2).val : ℝ) * (2 / 2 ^ 1) + 2 / 2 ^ 1
    have hval1 : ((1 : Fin 2).val : ℝ) = 1 := by norm_num
    rw [hval1]
    constructor <;> linarith
  have hpot : ∀ i : Fin 8, 0 < laplacePotential q z (w i) := fun i ↦ by
    rw [laplacePotential_def]
    refine Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty
    have hdist_pos : 0 < dist (w i) (z j) := dist_pos.mpr fun hEq ↦ by
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hEq
      have hi0 : (0 : ℝ) ≤ (idxCoord i 0).val := Nat.cast_nonneg _
      have hj1 : ((idxCoord j 0).val : ℝ) ≤ 1 := by
        exact_mod_cast Nat.lt_succ_iff.mp (idxCoord j 0).isLt
      change 1 + ((idxCoord i 0).val : ℝ) / 2 + 1 / 4 = ((idxCoord j 0).val : ℝ) / 2 + 1 / 4 at h0
      linarith
    exact mul_pos (by simp [q]) (inv_pos.mpr hdist_pos)
  refine ⟨hne, hcl, hz, hw, hpot, ?_⟩
  have htm := tm_ranks3D (q := q) B c1 c2 hne hz hw (by norm_num : (0 : ℝ) < 1 / 10)
  have hQ : (∑ j : Fin 8, |q j|) = 8 := by simp [q]
  have hl : (B.subcube 1 c1).side = 1 := by
    simp [B, Cube3D.subcube_side, canonCube_side]
  dsimp only at htm
  rw [hcl, hQ, hl] at htm
  exact htm

end UnifiedTheorem1

end Papers.arxiv_2307_16303
