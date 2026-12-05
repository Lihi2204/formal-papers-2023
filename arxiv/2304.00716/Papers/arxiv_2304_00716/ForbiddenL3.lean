module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongtao Li, Lihua Feng, Yuejian Peng, "A
   Spectral Extremal Problem on Non-Bipartite Triangle-Free Graphs", arXiv:2304.00716v2,
   https://arxiv.org/abs/2304.00716, DOI: https://doi.org/10.37236/12009. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00716.Defs
public import Papers.arxiv_2304_00716.ForbiddenDefs
public import Papers.arxiv_2304_00716.LocalStructure
import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Papers.arxiv_2304_00716.ExtremalBounds
import Papers.arxiv_2304_00716.ExtremalPoly
import Papers.arxiv_2304_00716.ForbiddenHT
import Papers.arxiv_2304_00716.ForbiddenJL

/-!
# Spectral Perron Bounds for Subcases 1.1–1.2 and Unconditional $L_3$ Exclusion

This module establishes the Perron-vector spectral upper bounds for the mixed Subcase 1.1 and
two-sided Subcase 1.2 configurations (`adjSpectralRadius_subcase11Mixed_lt_sqrt` and
`adjSpectralRadius_subcase12TwoSided_lt_sqrt`), proves unconditional exclusion of $L_3$ for every
spectral extremal triangle-free non-bipartite graph of even size $m \ge 258$
(`isEmpty_embedding_graphL3_of_isSpectralExtremal`), and exports the complete Lemma 3.5 exclusion
`lem_L1234` (`arXiv:2304.00716v2`, under standard Lean axioms).

## Source correspondence

* Lemma 3.5 (`2023-11-29-non-bipartite_triangle-free.tex`, Section 3, lines 1009–1022):
  `isEmpty_embedding_graphL3_of_isSpectralExtremal`, `lem_L1234`.
* Subcase 1.1 mixed and Subcase 1.2 two-sided Perron bounds:
  `adjSpectralRadius_subcase11Mixed_lt_sqrt`, `adjSpectralRadius_subcase12TwoSided_lt_sqrt`.

## Formalization notes

* Strengthens the Appendix A exclusion of $L_3$ (`2023-11-29-non-bipartite_triangle-free.tex`,
  Appendix A, Proof of Lemma 3.5, where the displayed eigenvalue inequality is proved for
  $m \ge 4.7 \times 10^5$ and holds for all $m \ge 466323$; see `ForbiddenJL.lean` and `README.md`
  under `## Formalization Notes`) by proving `lem_L1234` unconditionally for all even $m \ge 258$
  via local structure and Perron-vector bounds.
-/

public section

namespace Papers.arxiv_2304_00716

open scoped Matrix

/-! ### 4. Subcase 1.1 Mixed and Subcase 1.2 Two-Sided Perron Bounds -/

private lemma sum_eq_zero_of_disj {V : Type*} {s : Finset V} {p : V → Prop} [DecidablePred p]
    {g : V → ℝ} (h : ∀ w ∈ s, ¬ p w) : (∑ w ∈ s, if p w then g w else 0) = 0 :=
  Finset.sum_eq_zero fun w hw ↦ ite_eq_right_iff.mpr fun hp ↦ absurd hp (h w hw)

private lemma sum_eq_self_of_all {V : Type*} {s : Finset V} {p : V → Prop} [DecidablePred p]
    {g : V → ℝ} (h : ∀ w ∈ s, p w) : (∑ w ∈ s, if p w then g w else 0) = ∑ w ∈ s, g w :=
  Finset.sum_congr rfl fun w hw ↦ ite_eq_left_iff.mpr fun hnp ↦ absurd (h w hw) hnp

private lemma subcase11_mixed_poly_absurd {m r a k1a k0 k2 x0 x1 x2 x3 x4 sX sZ1a sZ0 sZ2 : ℝ}
    (ha1 : 1 ≤ a) (hk1a1 : 1 ≤ k1a) (hk1a3 : k1a ≤ 3) (hk00 : 0 ≤ k0) (hk03 : k0 ≤ 3)
    (hk20 : 0 ≤ k2) (hk23 : k2 ≤ 3) (hk02 : 1 ≤ k0 + k2)
    (hm_real : m = (2 + k1a) * (a + 1) + 3 + k0 + k2) (hm258 : 258 ≤ m)
    (h15_lt : 15 < r) (hsq_ge : m - 5 / 2 ≤ r ^ 2) (hx0_pos : 0 < x0)
    (hE0 : r * x0 - x1 - x4 - sX - sZ0 = 0) (hE1 : r * x1 - x0 - x2 - sZ1a = 0)
    (hE2 : r * x2 - x1 - x3 - sX - sZ2 = 0) (hE3 : r * x3 - x2 - x4 = 0)
    (hE4 : r * x4 - x3 - x0 = 0) (hE5 : r * sX - a * (x0 + x2 + sZ1a) = 0)
    (hE6 : r * sZ1a - k1a * (x1 + sX) = 0) (hE7 : r * sZ0 - k0 * x0 = 0)
    (hE8 : r * sZ2 - k2 * x2 = 0) : False := by
  let c4 : ℝ := a * k0 * k1a + a * k0 + a * k1a * k2 + 3 * a * k1a + a * k2 + 4 * a +
    k0 * k1a + k0 * k2 + 3 * k0 + k1a * k2 + 3 * k1a + 3 * k2 + 5
  let c2 : ℝ := -(a * k0 * k1a * k2) - 2 * a * k0 * k1a - a * k0 - 2 * a * k1a * k2 -
    a * k1a - a * k2 - k0 * k1a * k2 - 2 * k0 * k1a - k0 * k2 - k0 - 2 * k1a * k2 - k1a - k2
  let c0 : ℝ := (a + 1) * k0 * k1a * k2
  let Q : ℝ := r ^ 8 - m * r ^ 6 + c4 * r ^ 4 - 2 * (a + 1) * r ^ 3 + c2 * r ^ 2 + c0
  let m0 : ℝ := r * (a * k1a * k2 * r ^ 2 - a * k1a * k2 - a * k1a * r ^ 4 +
    2 * a * k1a * r ^ 2 - a * r ^ 4 + a * r ^ 2 + k1a * k2 * r ^ 2 - k1a * k2 -
    k1a * r ^ 4 + 2 * k1a * r ^ 2 - k2 * r ^ 4 + k2 * r ^ 2 + r ^ 6 - 3 * r ^ 4 + r ^ 2)
  let m1 : ℝ := r ^ 2 * (-k2 * r ^ 2 + k2 + r ^ 4 - 2 * r ^ 2 + r)
  let m2 : ℝ := r ^ 2 * (-a * k1a + a * r ^ 3 - a * r - k1a + r ^ 3 + r ^ 2 - r)
  let m3 : ℝ := r * (a * k1a * k2 - a * k1a * r ^ 2 + a * r ^ 3 - a * r ^ 2 +
    k1a * k2 - k1a * r ^ 2 - k2 * r ^ 2 + r ^ 4 + r ^ 3 - r ^ 2)
  let m4 : ℝ := r ^ 2 * (a * k1a * k2 - a * k1a * r ^ 2 + a * k1a - a * r ^ 2 + a * r +
    k1a * k2 - k1a * r ^ 2 + k1a - k2 * r ^ 2 + r ^ 4 - 2 * r ^ 2 + r)
  let m5 : ℝ := r ^ 2 * (-k2 * r ^ 2 + k2 + r ^ 4 - 2 * r ^ 2 + r)
  let m6 : ℝ := r * (-a * k2 * r ^ 2 + a * k2 + a * r ^ 4 - 2 * a * r ^ 2 + a * r -
    k2 * r ^ 2 + k2 + r ^ 4 - 2 * r ^ 2 + r)
  let m7 : ℝ := a * k1a * k2 * r ^ 2 - a * k1a * k2 - a * k1a * r ^ 4 + 2 * a * k1a * r ^ 2 -
    a * r ^ 4 + a * r ^ 2 + k1a * k2 * r ^ 2 - k1a * k2 - k1a * r ^ 4 + 2 * k1a * r ^ 2 -
    k2 * r ^ 4 + k2 * r ^ 2 + r ^ 6 - 3 * r ^ 4 + r ^ 2
  let m8 : ℝ := r * (-a * k1a + a * r ^ 3 - a * r - k1a + r ^ 3 + r ^ 2 - r)
  have hQ_mul : Q * x0 = 0 := by
    dsimp only [Q, c4, c2, c0]; rw [hm_real]
    linear_combination m0 * hE0 + m1 * hE1 + m2 * hE2 + m3 * hE3 + m4 * hE4 +
      m5 * hE5 + m6 * hE6 + m7 * hE7 + m8 * hE8
  have hQ0 : Q = 0 := (mul_eq_zero.mp hQ_mul).resolve_right hx0_pos.ne'
  set t : ℝ := r ^ 2 - (m - 5 / 2); set D4 : ℝ := c4 - 5 / 2 * m + 25 / 4
  set u' : ℝ := a - 1; set z' : ℝ := k1a - 1; set s' : ℝ := k0 + k2 - 1
  have ⟨hu', hz', hs'⟩ : 0 ≤ u' ∧ 0 ≤ z' ∧ 0 ≤ s' := ⟨by linarith, by linarith, by linarith⟩
  have hD4_lb : 82 * a + 37 ≤ 60 * D4 - 8 * (a + 1) := by
    have hid : 60 * (D4 - k0 * k2) - 8 * (a + 1) =
        60 * s' * u' * z' + 120 * s' * u' + 120 * s' * z' + 210 * s' +
          90 * u' * z' + 82 * u' + 180 * z' + 119 := by
      dsimp [D4, c4, u', z', s']; rw [hm_real]; ring
    have : 0 ≤ 60 * s' * u' * z' + 120 * s' * u' + 120 * s' * z' + 210 * s' + 90 * u' * z' := by
      positivity
    nlinarith only [hid, this, hu', hz', hk00, hk20]
  have hc2_lb : -(72 * a + 81) ≤ c2 := by
    have hk01 : k0 * k1a ≤ 9 := by nlinarith only [hk00, hk03, hk1a1, hk1a3]
    have hk12 : k1a * k2 ≤ 9 := by nlinarith only [hk20, hk23, hk1a1, hk1a3]
    have hk02p : k0 * k2 ≤ 9 := by nlinarith only [hk00, hk03, hk20, hk23]
    have hk012 : k0 * k1a * k2 ≤ 27 := by nlinarith only [hk01, hk20, hk23]
    have h72 : k0 * k1a * k2 + 2 * (k0 * k1a) + k0 + 2 * (k1a * k2) + k1a + k2 ≤ 72 := by linarith
    have := mul_le_mul_of_nonneg_left h72 (by linarith : 0 ≤ a)
    dsimp only [c2]; linarith
  have h2ar : 2 * (a + 1) * r < 8 * (a + 1) * r ^ 2 / 60 := by
    nlinarith only [show 0 < a + 1 by linarith, show 15 * r < r ^ 2 by nlinarith only [h15_lt]]
  have hsq_511 : (511 / 2 : ℝ) ≤ r ^ 2 := by linarith
  have hmid : 0 < r ^ 2 * D4 - 2 * (a + 1) * r + c2 := by
    have hmul := mul_le_mul_of_nonneg_left (show 82 * a + 37 + 8 * (a + 1) ≤ 60 * D4 by linarith)
      (by positivity : 0 ≤ r ^ 2)
    have hlow : (511 / 2) * (82 * a + 37) ≤ r ^ 2 * (82 * a + 37) :=
      mul_le_mul_of_nonneg_right hsq_511 (by linarith)
    linarith
  have ht : 0 ≤ t := sub_nonneg.mpr hsq_ge
  have hm5 : 0 ≤ m - 5 := by linarith
  have hQ_eq : Q = r ^ 4 * (t ^ 2 + (m - 5) * t) +
      r ^ 2 * (r ^ 2 * D4 - 2 * (a + 1) * r + c2) + c0 := by dsimp [Q, t, D4]; ring
  have hc0_nn : 0 ≤ c0 := by dsimp [c0]; positivity
  have h1 : 0 ≤ r ^ 4 * (t ^ 2 + (m - 5) * t) := by positivity
  have h2 : 0 < r ^ 2 * (r ^ 2 * D4 - 2 * (a + 1) * r + c2) := mul_pos (by positivity) hmid
  linarith

/-- Perron bound for the Subcase 1.1 mixed configuration: if `H` is connected and partitions
into an induced `5`-cycle `u 0..4`, `X` (`a ≥ 1` twins on `{u 0, u 2}`), `Z₁ₐ` (`1 ≤ k₁ₐ ≤ 3`
twins on `{u 1} ∪ X`), `Z₀` (`k₀ ≤ 3` pendants on `u 0`), and `Z₂` (`k₂ ≤ 3` pendants on `u 2`)
with `1 ≤ k₀ + k₂` and `m = (2 + k₁ₐ) * (a + 1) + 3 + k₀ + k₂ ≥ 258`, then
`H.adjSpectralRadius < √(m - 5 / 2)`. -/
theorem adjSpectralRadius_subcase11Mixed_lt_sqrt {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hconn : H.Connected) (u : Fin 5 → V) (hu : Function.Injective u)
    {X Z₁ₐ Z₀ Z₂ : Finset V} (hX1 : 1 ≤ X.card) (hk1a1 : 1 ≤ Z₁ₐ.card) (hk1a3 : Z₁ₐ.card ≤ 3)
    (hk0 : Z₀.card ≤ 3) (hk2 : Z₂.card ≤ 3) (hk02 : 1 ≤ Z₀.card + Z₂.card)
    (hdis_uX : ∀ i w, w ∈ X → u i ≠ w) (hdis_uZ1 : ∀ i w, w ∈ Z₁ₐ → u i ≠ w)
    (hdis_uZ0 : ∀ i w, w ∈ Z₀ → u i ≠ w) (hdis_uZ2 : ∀ i w, w ∈ Z₂ → u i ≠ w)
    (hdis_XZ1 : Disjoint X Z₁ₐ) (hdis_XZ0 : Disjoint X Z₀) (hdis_XZ2 : Disjoint X Z₂)
    (hdis_Z10 : Disjoint Z₁ₐ Z₀) (hdis_Z12 : Disjoint Z₁ₐ Z₂) (hdis_Z02 : Disjoint Z₀ Z₂)
    (hcov : ∀ w : V, (∃ i : Fin 5, u i = w) ∨ w ∈ X ∨ w ∈ Z₁ₐ ∨ w ∈ Z₀ ∨ w ∈ Z₂)
    (hu_adj : ∀ i j : Fin 5, H.Adj (u i) (u j) ↔ (SimpleGraph.cycleGraph 5).Adj i j)
    (hX_u : ∀ w ∈ X, ∀ i : Fin 5, H.Adj w (u i) ↔ i = 0 ∨ i = 2)
    (hZ1_u : ∀ w ∈ Z₁ₐ, ∀ i : Fin 5, H.Adj w (u i) ↔ i = 1)
    (hZ0_u : ∀ w ∈ Z₀, ∀ i : Fin 5, H.Adj w (u i) ↔ i = 0)
    (hZ2_u : ∀ w ∈ Z₂, ∀ i : Fin 5, H.Adj w (u i) ↔ i = 2)
    (hXX : ∀ w₁ ∈ X, ∀ w₂ ∈ X, ¬ H.Adj w₁ w₂)
    (hXZ1 : ∀ w ∈ X, ∀ z ∈ Z₁ₐ, H.Adj w z) (hXZ0 : ∀ w ∈ X, ∀ z ∈ Z₀, ¬ H.Adj w z)
    (hXZ2 : ∀ w ∈ X, ∀ z ∈ Z₂, ¬ H.Adj w z)
    (hZ1Z1 : ∀ z₁ ∈ Z₁ₐ, ∀ z₂ ∈ Z₁ₐ, ¬ H.Adj z₁ z₂)
    (hZ10 : ∀ z₁ ∈ Z₁ₐ, ∀ z₀ ∈ Z₀, ¬ H.Adj z₁ z₀)
    (hZ12 : ∀ z₁ ∈ Z₁ₐ, ∀ z₂ ∈ Z₂, ¬ H.Adj z₁ z₂)
    (hZ00 : ∀ z₁ ∈ Z₀, ∀ z₂ ∈ Z₀, ¬ H.Adj z₁ z₂)
    (hZ02 : ∀ z₀ ∈ Z₀, ∀ z₂ ∈ Z₂, ¬ H.Adj z₀ z₂)
    (hZ22 : ∀ z₁ ∈ Z₂, ∀ z₂ ∈ Z₂, ¬ H.Adj z₁ z₂)
    {m : ℕ} (hm_eq : m = (2 + Z₁ₐ.card) * (X.card + 1) + 3 + Z₀.card + Z₂.card)
    (hm : 258 ≤ m) :
    H.adjSpectralRadius < Real.sqrt ((m : ℝ) - 5 / 2) := by
  classical
  set r : ℝ := H.adjSpectralRadius
  by_contra! hle
  have hm258 : (258 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h15_lt : 15 < r := lt_of_lt_of_le ((Real.lt_sqrt (by norm_num)).mpr (by linarith)) hle
  have hsq_ge : (m : ℝ) - 5 / 2 ≤ r ^ 2 :=
    Real.sq_sqrt (show 0 ≤ (m : ℝ) - 5 / 2 by linarith) ▸
      (sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith)).mpr hle
  obtain ⟨v, hv_pos, -, hv_eig⟩ := hconn.exists_pos_unit_eigenvector_adjSpectralRadius
  have hdu : ∀ {s : Finset V}, (∀ i w, w ∈ s → u i ≠ w) → Disjoint (Finset.univ.image u) s :=
    fun h ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
      let ⟨i, _, hi⟩ := Finset.mem_image.mp h1; h i _ (hi ▸ h2) rfl
  have hU : (Finset.univ : Finset V) = Finset.univ.image u ∪ (X ∪ (Z₁ₐ ∪ (Z₀ ∪ Z₂))) := by
    ext w; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
    exact hcov w
  have hd1 : Disjoint (Finset.univ.image u) (X ∪ (Z₁ₐ ∪ (Z₀ ∪ Z₂))) :=
    Finset.disjoint_union_right.mpr ⟨hdu hdis_uX, Finset.disjoint_union_right.mpr
      ⟨hdu hdis_uZ1, Finset.disjoint_union_right.mpr ⟨hdu hdis_uZ0, hdu hdis_uZ2⟩⟩⟩
  have hd2 : Disjoint X (Z₁ₐ ∪ (Z₀ ∪ Z₂)) := Finset.disjoint_union_right.mpr
    ⟨hdis_XZ1, Finset.disjoint_union_right.mpr ⟨hdis_XZ0, hdis_XZ2⟩⟩
  have hd3 : Disjoint Z₁ₐ (Z₀ ∪ Z₂) := Finset.disjoint_union_right.mpr ⟨hdis_Z10, hdis_Z12⟩
  have hrow : ∀ x : V, r * v x = (∑ i : Fin 5, if H.Adj x (u i) then v (u i) else 0) +
      (∑ w ∈ X, if H.Adj x w then v w else 0) + (∑ w ∈ Z₁ₐ, if H.Adj x w then v w else 0) +
      (∑ w ∈ Z₀, if H.Adj x w then v w else 0) + (∑ w ∈ Z₂, if H.Adj x w then v w else 0) :=
    fun x ↦ by
      have hx := congrFun hv_eig x
      simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, ite_mul, one_mul,
        zero_mul, Pi.smul_apply, smul_eq_mul] at hx
      change (Finset.univ.sum fun w ↦ if H.Adj x w then v w else 0) = r * v x at hx
      rw [hU, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_union hd3,
        Finset.sum_union hdis_Z02, Finset.sum_image (fun i _ j _ hij ↦ hu hij)] at hx
      linarith
  set sX := ∑ w ∈ X, v w; set sZ1a := ∑ w ∈ Z₁ₐ, v w
  set sZ0 := ∑ w ∈ Z₀, v w; set sZ2 := ∑ w ∈ Z₂, v w
  have hS_row : ∀ i₀ : Fin 5, (∑ i : Fin 5, if H.Adj (u i₀) (u i) then v (u i) else 0) =
      v (u (i₀ + 1)) + v (u (i₀ + 4)) := fun i₀ ↦ by
    rw [← Finset.sum_filter,
      show Finset.univ.filter (fun i ↦ H.Adj (u i₀) (u i)) = {i₀ + 1, i₀ + 4} from by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, hu_adj]; revert i₀ i; decide,
      Finset.sum_pair (by revert i₀; decide)]
  have hE_u : ∀ i₀ : Fin 5, (∑ w ∈ X, if H.Adj (u i₀) w then v w else 0) +
      (∑ w ∈ Z₁ₐ, if H.Adj (u i₀) w then v w else 0) +
      (∑ w ∈ Z₀, if H.Adj (u i₀) w then v w else 0) +
      (∑ w ∈ Z₂, if H.Adj (u i₀) w then v w else 0) =
      r * v (u i₀) - v (u (i₀ + 1)) - v (u (i₀ + 4)) := fun i₀ ↦ by
    linarith [hrow (u i₀), hS_row i₀]
  have hE0 : r * v (u 0) - v (u 1) - v (u 4) - sX - sZ0 = 0 := by
    have he := hE_u 0
    rw [sum_eq_self_of_all (g := v) fun w hw ↦ ((hX_u w hw 0).mpr (Or.inl rfl)).symm,
      sum_eq_zero_of_disj (g := v) fun w hw h ↦ absurd ((hZ1_u w hw 0).mp h.symm) (by decide),
      sum_eq_self_of_all (g := v) fun w hw ↦ ((hZ0_u w hw 0).mpr rfl).symm,
      sum_eq_zero_of_disj (g := v) fun w hw h ↦ absurd ((hZ2_u w hw 0).mp h.symm) (by decide)] at he
    simp only [Fin.reduceAdd] at he; linarith
  have hE1 : r * v (u 1) - v (u 0) - v (u 2) - sZ1a = 0 := by
    have he := hE_u 1
    rw [sum_eq_zero_of_disj (g := v) fun w hw h ↦ by
        rcases (hX_u w hw 1).mp h.symm with h' | h' <;> exact absurd h' (by decide),
      sum_eq_self_of_all (g := v) fun w hw ↦ ((hZ1_u w hw 1).mpr rfl).symm,
      sum_eq_zero_of_disj (g := v) fun w hw h ↦ absurd ((hZ0_u w hw 1).mp h.symm) (by decide),
      sum_eq_zero_of_disj (g := v) fun w hw h ↦ absurd ((hZ2_u w hw 1).mp h.symm) (by decide)] at he
    simp only [Fin.reduceAdd] at he; linarith
  have hE2 : r * v (u 2) - v (u 1) - v (u 3) - sX - sZ2 = 0 := by
    have he := hE_u 2
    rw [sum_eq_self_of_all (g := v) fun w hw ↦ ((hX_u w hw 2).mpr (Or.inr rfl)).symm,
      sum_eq_zero_of_disj (g := v) fun w hw h ↦ absurd ((hZ1_u w hw 2).mp h.symm) (by decide),
      sum_eq_zero_of_disj (g := v) fun w hw h ↦ absurd ((hZ0_u w hw 2).mp h.symm) (by decide),
      sum_eq_self_of_all (g := v) fun w hw ↦ ((hZ2_u w hw 2).mpr rfl).symm] at he
    simp only [Fin.reduceAdd] at he; linarith
  have hE3 : r * v (u 3) - v (u 2) - v (u 4) = 0 := by
    have he := hE_u 3
    rw [sum_eq_zero_of_disj (g := v) fun w hw h ↦ by
        rcases (hX_u w hw 3).mp h.symm with h' | h' <;> exact absurd h' (by decide),
      sum_eq_zero_of_disj (g := v) fun w hw h ↦ absurd ((hZ1_u w hw 3).mp h.symm) (by decide),
      sum_eq_zero_of_disj (g := v) fun w hw h ↦ absurd ((hZ0_u w hw 3).mp h.symm) (by decide),
      sum_eq_zero_of_disj (g := v) fun w hw h ↦ absurd ((hZ2_u w hw 3).mp h.symm) (by decide)] at he
    simp only [Fin.reduceAdd] at he; linarith
  have hE4 : r * v (u 4) - v (u 3) - v (u 0) = 0 := by
    have he := hE_u 4
    rw [sum_eq_zero_of_disj (g := v) fun w hw h ↦ by
        rcases (hX_u w hw 4).mp h.symm with h' | h' <;> exact absurd h' (by decide),
      sum_eq_zero_of_disj (g := v) fun w hw h ↦ absurd ((hZ1_u w hw 4).mp h.symm) (by decide),
      sum_eq_zero_of_disj (g := v) fun w hw h ↦ absurd ((hZ0_u w hw 4).mp h.symm) (by decide),
      sum_eq_zero_of_disj (g := v) fun w hw h ↦ absurd ((hZ2_u w hw 4).mp h.symm) (by decide)] at he
    simp only [Fin.reduceAdd] at he; linarith
  have hsum_blk : ∀ (S : Finset V) (rhs : ℝ), (∀ x ∈ S, r * v x = rhs) →
      r * (∑ x ∈ S, v x) - (S.card : ℝ) * rhs = 0 := fun S rhs hS ↦ by
    rw [Finset.mul_sum, Finset.sum_congr rfl hS, Finset.sum_const, nsmul_eq_mul]; ring
  have hE5 : r * sX - (X.card : ℝ) * (v (u 0) + v (u 2) + sZ1a) = 0 :=
    hsum_blk X _ fun w hw ↦ by
      have h := hrow w
      rw [show (∑ i : Fin 5, if H.Adj w (u i) then v (u i) else 0) = v (u 0) + v (u 2) from by
          rw [Fin.sum_univ_five]; simp [hX_u w hw],
        sum_eq_zero_of_disj (fun w' hw' ↦ hXX w hw w' hw'),
        sum_eq_self_of_all (fun z hz ↦ hXZ1 w hw z hz),
        sum_eq_zero_of_disj (fun z hz ↦ hXZ0 w hw z hz),
        sum_eq_zero_of_disj (fun z hz ↦ hXZ2 w hw z hz)] at h
      linarith
  have hE6 : r * sZ1a - (Z₁ₐ.card : ℝ) * (v (u 1) + sX) = 0 :=
    hsum_blk Z₁ₐ _ fun z hz ↦ by
      have h := hrow z
      rw [show (∑ i : Fin 5, if H.Adj z (u i) then v (u i) else 0) = v (u 1) from by
          rw [Fin.sum_univ_five]; simp [hZ1_u z hz],
        sum_eq_self_of_all (fun w hw ↦ (hXZ1 w hw z hz).symm),
        sum_eq_zero_of_disj (fun z' hz' ↦ hZ1Z1 z hz z' hz'),
        sum_eq_zero_of_disj (fun z₀ hz₀ ↦ hZ10 z hz z₀ hz₀),
        sum_eq_zero_of_disj (fun z₂ hz₂ ↦ hZ12 z hz z₂ hz₂)] at h
      linarith
  have hE7 : r * sZ0 - (Z₀.card : ℝ) * v (u 0) = 0 :=
    hsum_blk Z₀ _ fun z hz ↦ by
      have h := hrow z
      rw [show (∑ i : Fin 5, if H.Adj z (u i) then v (u i) else 0) = v (u 0) from by
          rw [Fin.sum_univ_five]; simp [hZ0_u z hz],
        sum_eq_zero_of_disj (fun w hw hadj ↦ hXZ0 w hw z hz hadj.symm),
        sum_eq_zero_of_disj (fun z₁ hz₁ hadj ↦ hZ10 z₁ hz₁ z hz hadj.symm),
        sum_eq_zero_of_disj (fun z' hz' ↦ hZ00 z hz z' hz'),
        sum_eq_zero_of_disj (fun z₂ hz₂ ↦ hZ02 z hz z₂ hz₂)] at h
      linarith
  have hE8 : r * sZ2 - (Z₂.card : ℝ) * v (u 2) = 0 :=
    hsum_blk Z₂ _ fun z hz ↦ by
      have h := hrow z
      rw [show (∑ i : Fin 5, if H.Adj z (u i) then v (u i) else 0) = v (u 2) from by
          rw [Fin.sum_univ_five]; simp [hZ2_u z hz],
        sum_eq_zero_of_disj (fun w hw hadj ↦ hXZ2 w hw z hz hadj.symm),
        sum_eq_zero_of_disj (fun z₁ hz₁ hadj ↦ hZ12 z₁ hz₁ z hz hadj.symm),
        sum_eq_zero_of_disj (fun z₀ hz₀ hadj ↦ hZ02 z₀ hz₀ z hz hadj.symm),
        sum_eq_zero_of_disj (fun z' hz' ↦ hZ22 z hz z' hz')] at h
      linarith
  have hm_real : (m : ℝ) = (2 + (Z₁ₐ.card : ℝ)) * ((X.card : ℝ) + 1) + 3 +
      (Z₀.card : ℝ) + (Z₂.card : ℝ) := by rw [hm_eq]; push_cast; ring
  exact subcase11_mixed_poly_absurd (by exact_mod_cast hX1) (by exact_mod_cast hk1a1)
    (by exact_mod_cast hk1a3) (by positivity) (by exact_mod_cast hk0) (by positivity)
    (by exact_mod_cast hk2) (by exact_mod_cast hk02) hm_real hm258 h15_lt hsq_ge (hv_pos (u 0))
    hE0 hE1 hE2 hE3 hE4 hE5 hE6 hE7 hE8

private lemma subcase12_two_sided_poly_absurd {m r a b k1 k2 xA0 sA1 xB0 sB1 xS sZ1 sZ2 : ℝ}
    (ha3 : 3 ≤ a) (hb3 : 3 ≤ b) (hk10 : 0 ≤ k1) (hk20 : 0 ≤ k2) (hk12 : 1 ≤ k1 + k2)
    (hm_real : m = a * b + 1 + k1 * (a - 1) + k2 * (b - 1))
    (hm258 : 258 ≤ m) (h15_lt : 15 < r) (hsq_ge : m - 5 / 2 ≤ r ^ 2) (hsA1_pos : 0 < sA1)
    (hE1 : r * xA0 - sB1 - xS = 0) (hE2 : r * sA1 - (a - 1) * (xB0 + sB1 + sZ1) = 0)
    (hE3 : r * xB0 - sA1 - xS = 0) (hE4 : r * sB1 - (b - 1) * (xA0 + sA1 + sZ2) = 0)
    (hE5 : r * xS - xA0 - xB0 = 0) (hE6 : r * sZ1 - k1 * sA1 = 0)
    (hE7 : r * sZ2 - k2 * sB1 = 0) : False := by
  let c2 : ℝ := a * b * k1 * k2 + a * b * k1 + a * b * k2 + 3 * a * b - a * k1 * k2 + a * k1 -
    a * k2 - 2 * a - b * k1 * k2 - b * k1 + b * k2 - 2 * b + k1 * k2 - k1 - k2 + 1
  let P12 : ℝ := r ^ 6 - m * r ^ 4 + c2 * r ^ 2 -
    (a - 1) * (b - 1) * (2 * r + 2 * k1 * k2 + k1 + k2)
  let n1 : ℝ := (a - 1) * (-b * k2 + b * r ^ 3 - b * r + k2 - r ^ 3 + r ^ 2 + r)
  let n2 : ℝ := r * (-b * k2 * r ^ 2 + 2 * b * k2 - b * r ^ 2 + b + k2 * r ^ 2 - 2 * k2 +
    r ^ 4 - r ^ 2 - 1)
  let n3 : ℝ := (a - 1) * (r - 1) * (-b * k2 * r - b * k2 - b * r + k2 * r + k2 +
    r ^ 3 + r ^ 2 + r)
  let n4 : ℝ := r * (a - 1) * (r - 1) * (r ^ 2 + r - 1)
  let n5 : ℝ := r * (a - 1) * (-b * k2 + b * r - b + k2 + r ^ 2 - r + 1)
  let n6 : ℝ := (a - 1) * (-b * k2 * r ^ 2 + 2 * b * k2 - b * r ^ 2 + b + k2 * r ^ 2 - 2 * k2 +
    r ^ 4 - r ^ 2 - 1)
  let n7 : ℝ := (a - 1) * (b - 1) * (r - 1) * (r ^ 2 + r - 1)
  have hP_mul : P12 * sA1 = 0 := by
    dsimp only [P12, c2]; rw [hm_real]
    linear_combination n1 * hE1 + n2 * hE2 + n3 * hE3 + n4 * hE4 +
      n5 * hE5 + n6 * hE6 + n7 * hE7
  have hP0 : P12 = 0 := (mul_eq_zero.mp hP_mul).resolve_right hsA1_pos.ne'
  set t : ℝ := r ^ 2 - (m - 5 / 2); set D12 : ℝ := c2 - 5 / 2 * m + 25 / 4
  set u : ℝ := a - 3; set v : ℝ := b - 3
  have ⟨hu, hv⟩ : 0 ≤ u ∧ 0 ≤ v := ⟨by linarith, by linarith⟩
  have hD12_lb : 4 * (30 + 2 * k1 * k2 + k1 + k2) * (a - 1) * (b - 1) < 900 * D12 := by
    have hid : 900 * D12 - 4 * (30 + 2 * k1 * k2 + k1 + k2) * (a - 1) * (b - 1) - 10 * (m - 258) =
        u * v * (892 * k1 * k2 + 896 * k1 + 896 * k2 + 320) +
        u * (1784 * k1 * k2 + 1332 * (k1 + k2 - 1) + 460 * k2 + 612) +
        v * (1784 * k1 * k2 + 1332 * (k1 + k2 - 1) + 460 * k1 + 612) +
        3568 * k1 * k2 + 2664 * (k1 + k2 - 1) + 2189 := by
      dsimp [D12, c2, u, v]; rw [hm_real]; ring
    have : 0 ≤ k1 * k2 := mul_nonneg hk10 hk20
    have : 0 ≤ k1 + k2 - 1 := by linarith
    nlinarith only [hid, hm258, show 0 ≤ u * v * (892 * k1 * k2 + 896 * k1 + 896 * k2 + 320) by
        positivity,
      show 0 ≤ u * (1784 * k1 * k2 + 1332 * (k1 + k2 - 1) + 460 * k2 + 612) by positivity,
      show 0 ≤ v * (1784 * k1 * k2 + 1332 * (k1 + k2 - 1) + 460 * k1 + 612) by positivity,
      show 0 ≤ 3568 * k1 * k2 + 2664 * (k1 + k2 - 1) by positivity]
  have h225_r : 225 * (2 * r + 2 * k1 * k2 + k1 + k2) < (30 + 2 * k1 * k2 + k1 + k2) * r ^ 2 := by
    have hr450 : 450 * r < 30 * r ^ 2 := by nlinarith only [h15_lt]
    have hk_mul : 225 * (2 * k1 * k2 + k1 + k2) ≤ r ^ 2 * (2 * k1 * k2 + k1 + k2) :=
      mul_le_mul_of_nonneg_right (by nlinarith only [h15_lt]) (by positivity)
    linarith only [hr450, hk_mul]
  have h900_lt : 900 * ((a - 1) * (b - 1) * (2 * r + 2 * k1 * k2 + k1 + k2)) <
      900 * (r ^ 2 * D12) := by
    have hmul1 : 900 * ((a - 1) * (b - 1) * (2 * r + 2 * k1 * k2 + k1 + k2)) <
        4 * (a - 1) * (b - 1) * ((30 + 2 * k1 * k2 + k1 + k2) * r ^ 2) := by
      have hpos4 : 0 < 4 * (a - 1) * (b - 1) := by nlinarith only [ha3, hb3]
      linarith only [mul_lt_mul_of_pos_left h225_r hpos4]
    have hmul2 := mul_lt_mul_of_pos_right hD12_lb (by positivity : 0 < r ^ 2)
    linarith only [hmul1, hmul2]
  have ht : 0 ≤ t := sub_nonneg.mpr hsq_ge
  have hm5 : 0 ≤ m - 5 := by linarith only [hm258]
  have hP_eq : P12 = r ^ 2 * (t ^ 2 + (m - 5) * t + D12) -
      (a - 1) * (b - 1) * (2 * r + 2 * k1 * k2 + k1 + k2) := by dsimp [P12, t, D12]; ring
  have h1 : r ^ 2 * D12 ≤ r ^ 2 * (t ^ 2 + (m - 5) * t + D12) :=
    mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg t, hm5, ht]) (sq_nonneg r)
  linarith only [hP0, hP_eq, show (a - 1) * (b - 1) * (2 * r + 2 * k1 * k2 + k1 + k2) < r ^ 2 * D12
    by linarith only [h900_lt], h1]

/-- Perron bound for the Subcase 1.2 two-sided configuration: if `H` is connected and partitions
into `{a₀}`, `A₁` (`2 ≤ |A₁|`), `{b₀}`, `B₁` (`2 ≤ |B₁|`), `{s}`, `Z₁` (`k₁ ≤ 3`), and `Z₂`
(`k₂ ≤ 3`) with `1 ≤ k₁ + k₂` and `m = (|A₁| + 1) * (|B₁| + 1) + 1 + k₁ * |A₁| + k₂ * |B₁| ≥ 258`,
then `H.adjSpectralRadius < √(m - 5 / 2)`. -/
theorem adjSpectralRadius_subcase12TwoSided_lt_sqrt {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hconn : H.Connected) (a₀ b₀ s : V)
    (ha0b0 : a₀ ≠ b₀) (ha0s : a₀ ≠ s) (hb0s : b₀ ≠ s)
    {A₁ B₁ Z₁ Z₂ : Finset V} (hA1 : 2 ≤ A₁.card) (hB1 : 2 ≤ B₁.card)
    (_hk1 : Z₁.card ≤ 3) (_hk2 : Z₂.card ≤ 3) (hk12 : 1 ≤ Z₁.card + Z₂.card)
    (hdis_A1 : ∀ x ∈ A₁, x ≠ a₀ ∧ x ≠ b₀ ∧ x ≠ s)
    (hdis_B1 : ∀ y ∈ B₁, y ≠ a₀ ∧ y ≠ b₀ ∧ y ≠ s)
    (hdis_Z1 : ∀ z ∈ Z₁, z ≠ a₀ ∧ z ≠ b₀ ∧ z ≠ s)
    (hdis_Z2 : ∀ z ∈ Z₂, z ≠ a₀ ∧ z ≠ b₀ ∧ z ≠ s)
    (hdis_AB : Disjoint A₁ B₁) (hdis_AZ1 : Disjoint A₁ Z₁) (hdis_AZ2 : Disjoint A₁ Z₂)
    (hdis_BZ1 : Disjoint B₁ Z₁) (hdis_BZ2 : Disjoint B₁ Z₂) (hdis_Z12 : Disjoint Z₁ Z₂)
    (hcov : ∀ w : V, w = a₀ ∨ w = b₀ ∨ w = s ∨ w ∈ A₁ ∨ w ∈ B₁ ∨ w ∈ Z₁ ∨ w ∈ Z₂)
    (h_a0b0 : ¬ H.Adj a₀ b₀) (h_a0s : H.Adj a₀ s) (h_b0s : H.Adj b₀ s)
    (h_a0A1 : ∀ x ∈ A₁, ¬ H.Adj a₀ x) (h_a0B1 : ∀ y ∈ B₁, H.Adj a₀ y)
    (h_a0Z1 : ∀ z ∈ Z₁, ¬ H.Adj a₀ z) (h_a0Z2 : ∀ z ∈ Z₂, ¬ H.Adj a₀ z)
    (h_b0A1 : ∀ x ∈ A₁, H.Adj b₀ x) (h_b0B1 : ∀ y ∈ B₁, ¬ H.Adj b₀ y)
    (h_b0Z1 : ∀ z ∈ Z₁, ¬ H.Adj b₀ z) (h_b0Z2 : ∀ z ∈ Z₂, ¬ H.Adj b₀ z)
    (h_sA1 : ∀ x ∈ A₁, ¬ H.Adj s x) (h_sB1 : ∀ y ∈ B₁, ¬ H.Adj s y)
    (h_sZ1 : ∀ z ∈ Z₁, ¬ H.Adj s z) (h_sZ2 : ∀ z ∈ Z₂, ¬ H.Adj s z)
    (h_A1A1 : ∀ x₁ ∈ A₁, ∀ x₂ ∈ A₁, ¬ H.Adj x₁ x₂)
    (h_A1B1 : ∀ x ∈ A₁, ∀ y ∈ B₁, H.Adj x y)
    (h_A1Z1 : ∀ x ∈ A₁, ∀ z ∈ Z₁, H.Adj x z) (h_A1Z2 : ∀ x ∈ A₁, ∀ z ∈ Z₂, ¬ H.Adj x z)
    (h_B1B1 : ∀ y₁ ∈ B₁, ∀ y₂ ∈ B₁, ¬ H.Adj y₁ y₂)
    (h_B1Z1 : ∀ y ∈ B₁, ∀ z ∈ Z₁, ¬ H.Adj y z) (h_B1Z2 : ∀ y ∈ B₁, ∀ z ∈ Z₂, H.Adj y z)
    (h_Z1Z1 : ∀ z₁ ∈ Z₁, ∀ z₂ ∈ Z₁, ¬ H.Adj z₁ z₂)
    (h_Z1Z2 : ∀ z₁ ∈ Z₁, ∀ z₂ ∈ Z₂, ¬ H.Adj z₁ z₂)
    (h_Z2Z2 : ∀ z₁ ∈ Z₂, ∀ z₂ ∈ Z₂, ¬ H.Adj z₁ z₂)
    {m : ℕ} (hm_eq : m = (A₁.card + 1) * (B₁.card + 1) + 1 + Z₁.card * A₁.card + Z₂.card * B₁.card)
    (hm : 258 ≤ m) :
    H.adjSpectralRadius < Real.sqrt ((m : ℝ) - 5 / 2) := by
  classical
  set r : ℝ := H.adjSpectralRadius
  by_contra! hle
  have hm258 : (258 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h15_lt : 15 < r := lt_of_lt_of_le ((Real.lt_sqrt (by norm_num)).mpr (by linarith)) hle
  have hsq_ge : (m : ℝ) - 5 / 2 ≤ r ^ 2 :=
    Real.sq_sqrt (show 0 ≤ (m : ℝ) - 5 / 2 by linarith) ▸
      (sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith)).mpr hle
  obtain ⟨v, hv_pos, -, hv_eig⟩ := hconn.exists_pos_unit_eigenvector_adjSpectralRadius
  set T : Finset V := A₁ ∪ (B₁ ∪ (Z₁ ∪ Z₂))
  have hda : Disjoint ({a₀} : Finset V) ({b₀} ∪ ({s} ∪ T)) :=
    Finset.disjoint_singleton_left.mpr fun h ↦ by
      simp only [Finset.mem_union, Finset.mem_singleton, T] at h
      rcases h with rfl | rfl | h | h | h | h
      exacts [ha0b0 rfl, ha0s rfl, (hdis_A1 a₀ h).1 rfl, (hdis_B1 a₀ h).1 rfl,
        (hdis_Z1 a₀ h).1 rfl, (hdis_Z2 a₀ h).1 rfl]
  have hdb : Disjoint ({b₀} : Finset V) ({s} ∪ T) :=
    Finset.disjoint_singleton_left.mpr fun h ↦ by
      simp only [Finset.mem_union, Finset.mem_singleton, T] at h
      rcases h with rfl | h | h | h | h
      exacts [hb0s rfl, (hdis_A1 b₀ h).2.1 rfl, (hdis_B1 b₀ h).2.1 rfl,
        (hdis_Z1 b₀ h).2.1 rfl, (hdis_Z2 b₀ h).2.1 rfl]
  have hds' : Disjoint ({s} : Finset V) T :=
    Finset.disjoint_singleton_left.mpr fun h ↦ by
      simp only [Finset.mem_union, T] at h
      rcases h with h | h | h | h
      exacts [(hdis_A1 s h).2.2 rfl, (hdis_B1 s h).2.2 rfl,
        (hdis_Z1 s h).2.2 rfl, (hdis_Z2 s h).2.2 rfl]
  have hdA : Disjoint A₁ (B₁ ∪ (Z₁ ∪ Z₂)) := Finset.disjoint_union_right.mpr
    ⟨hdis_AB, Finset.disjoint_union_right.mpr ⟨hdis_AZ1, hdis_AZ2⟩⟩
  have hdB : Disjoint B₁ (Z₁ ∪ Z₂) := Finset.disjoint_union_right.mpr ⟨hdis_BZ1, hdis_BZ2⟩
  have hU : (Finset.univ : Finset V) = {a₀} ∪ ({b₀} ∪ ({s} ∪ T)) := by
    ext w; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, true_iff, T]
    exact hcov w
  have hrow : ∀ x : V, r * v x = (if H.Adj x a₀ then v a₀ else 0) +
      (if H.Adj x b₀ then v b₀ else 0) + (if H.Adj x s then v s else 0) +
      (∑ w ∈ A₁, if H.Adj x w then v w else 0) + (∑ w ∈ B₁, if H.Adj x w then v w else 0) +
      (∑ w ∈ Z₁, if H.Adj x w then v w else 0) + (∑ w ∈ Z₂, if H.Adj x w then v w else 0) :=
    fun x ↦ by
      have hx := congrFun hv_eig x
      simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, ite_mul, one_mul,
        zero_mul, Pi.smul_apply, smul_eq_mul] at hx
      change (Finset.univ.sum fun w ↦ if H.Adj x w then v w else 0) = r * v x at hx
      rw [hU, Finset.sum_union hda, Finset.sum_union hdb, Finset.sum_union hds',
        Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton] at hx
      dsimp only [T] at hx
      rw [Finset.sum_union hdA, Finset.sum_union hdB, Finset.sum_union hdis_Z12] at hx
      linarith
  set sA1 := ∑ w ∈ A₁, v w; set sB1 := ∑ w ∈ B₁, v w
  set sZ1 := ∑ w ∈ Z₁, v w; set sZ2 := ∑ w ∈ Z₂, v w
  have hsum_blk : ∀ (S : Finset V) (rhs : ℝ), (∀ x ∈ S, r * v x = rhs) →
      r * (∑ x ∈ S, v x) - (S.card : ℝ) * rhs = 0 := fun S rhs hS ↦ by
    rw [Finset.mul_sum, Finset.sum_congr rfl hS, Finset.sum_const, nsmul_eq_mul]; ring
  have hE1 : r * v a₀ - sB1 - v s = 0 := by
    have h := hrow a₀
    rw [ite_eq_right (H.loopless.irrefl a₀), ite_eq_right h_a0b0, ite_eq_left h_a0s,
      sum_eq_zero_of_disj h_a0A1, sum_eq_self_of_all h_a0B1,
      sum_eq_zero_of_disj h_a0Z1, sum_eq_zero_of_disj h_a0Z2] at h
    linarith only [h]
  have hE2 : r * sA1 - (((A₁.card : ℝ) + 1) - 1) * (v b₀ + sB1 + sZ1) = 0 := by
    rw [show ((A₁.card : ℝ) + 1) - 1 = (A₁.card : ℝ) by ring]
    exact hsum_blk A₁ _ fun x hx ↦ by
      have h := hrow x
      rw [ite_eq_right (fun h' ↦ h_a0A1 x hx h'.symm), ite_eq_left (h_b0A1 x hx).symm,
        ite_eq_right (fun h' ↦ h_sA1 x hx h'.symm),
        sum_eq_zero_of_disj (fun w hw ↦ h_A1A1 x hx w hw),
        sum_eq_self_of_all (fun y hy ↦ h_A1B1 x hx y hy),
        sum_eq_self_of_all (fun z hz ↦ h_A1Z1 x hx z hz),
        sum_eq_zero_of_disj (fun z hz ↦ h_A1Z2 x hx z hz)] at h
      linarith only [h]
  have hE3 : r * v b₀ - sA1 - v s = 0 := by
    have h := hrow b₀
    rw [ite_eq_right (fun h' ↦ h_a0b0 h'.symm), ite_eq_right (H.loopless.irrefl b₀),
      ite_eq_left h_b0s, sum_eq_self_of_all h_b0A1, sum_eq_zero_of_disj h_b0B1,
      sum_eq_zero_of_disj h_b0Z1, sum_eq_zero_of_disj h_b0Z2] at h
    linarith only [h]
  have hE4 : r * sB1 - (((B₁.card : ℝ) + 1) - 1) * (v a₀ + sA1 + sZ2) = 0 := by
    rw [show ((B₁.card : ℝ) + 1) - 1 = (B₁.card : ℝ) by ring]
    exact hsum_blk B₁ _ fun y hy ↦ by
      have h := hrow y
      rw [ite_eq_left (h_a0B1 y hy).symm, ite_eq_right (fun h' ↦ h_b0B1 y hy h'.symm),
        ite_eq_right (fun h' ↦ h_sB1 y hy h'.symm),
        sum_eq_self_of_all (fun x hx ↦ (h_A1B1 x hx y hy).symm),
        sum_eq_zero_of_disj (fun w hw ↦ h_B1B1 y hy w hw),
        sum_eq_zero_of_disj (fun z hz ↦ h_B1Z1 y hy z hz),
        sum_eq_self_of_all (fun z hz ↦ h_B1Z2 y hy z hz)] at h
      linarith only [h]
  have hE5 : r * v s - v a₀ - v b₀ = 0 := by
    have h := hrow s
    rw [ite_eq_left h_a0s.symm, ite_eq_left h_b0s.symm, ite_eq_right (H.loopless.irrefl s),
      sum_eq_zero_of_disj h_sA1, sum_eq_zero_of_disj h_sB1,
      sum_eq_zero_of_disj h_sZ1, sum_eq_zero_of_disj h_sZ2] at h
    linarith only [h]
  have hE6 : r * sZ1 - (Z₁.card : ℝ) * sA1 = 0 :=
    hsum_blk Z₁ _ fun z hz ↦ by
      have h := hrow z
      rw [ite_eq_right (fun h' ↦ h_a0Z1 z hz h'.symm),
        ite_eq_right (fun h' ↦ h_b0Z1 z hz h'.symm),
        ite_eq_right (fun h' ↦ h_sZ1 z hz h'.symm),
        sum_eq_self_of_all (fun x hx ↦ (h_A1Z1 x hx z hz).symm),
        sum_eq_zero_of_disj (fun y hy hadj ↦ h_B1Z1 y hy z hz hadj.symm),
        sum_eq_zero_of_disj (fun z' hz' ↦ h_Z1Z1 z hz z' hz'),
        sum_eq_zero_of_disj (fun z₂ hz₂ ↦ h_Z1Z2 z hz z₂ hz₂)] at h
      linarith only [h]
  have hE7 : r * sZ2 - (Z₂.card : ℝ) * sB1 = 0 :=
    hsum_blk Z₂ _ fun z hz ↦ by
      have h := hrow z
      rw [ite_eq_right (fun h' ↦ h_a0Z2 z hz h'.symm),
        ite_eq_right (fun h' ↦ h_b0Z2 z hz h'.symm),
        ite_eq_right (fun h' ↦ h_sZ2 z hz h'.symm),
        sum_eq_zero_of_disj (fun x hx hadj ↦ h_A1Z2 x hx z hz hadj.symm),
        sum_eq_self_of_all (fun y hy ↦ (h_B1Z2 y hy z hz).symm),
        sum_eq_zero_of_disj (fun z₁ hz₁ hadj ↦ h_Z1Z2 z₁ hz₁ z hz hadj.symm),
        sum_eq_zero_of_disj (fun z' hz' ↦ h_Z2Z2 z hz z' hz')] at h
      linarith only [h]
  have hm_real : (m : ℝ) = ((A₁.card : ℝ) + 1) * ((B₁.card : ℝ) + 1) + 1 +
      (Z₁.card : ℝ) * (((A₁.card : ℝ) + 1) - 1) +
      (Z₂.card : ℝ) * (((B₁.card : ℝ) + 1) - 1) := by rw [hm_eq]; push_cast; ring
  exact subcase12_two_sided_poly_absurd (by exact_mod_cast Nat.succ_le_succ hA1)
    (by exact_mod_cast Nat.succ_le_succ hB1) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by exact_mod_cast hk12) hm_real hm258 h15_lt hsq_ge
    (Finset.sum_pos (fun w _ ↦ hv_pos w) (Finset.card_pos.mp (by omega)))
    hE1 hE2 hE3 hE4 hE5 hE6 hE7

/-! ### 5. Unconditional Exclusion of $L_3$ and Complete `lem_L1234` -/

/-- Exclusion of two adjacent `C_5`-pendants attached to adjacent cycle vertices via `T_1`. -/
theorem not_T1_of_adj_pendants {V : Type*} {H : SimpleGraph V} (hT1 : IsEmpty (graphT1 ↪g H))
    (f : SimpleGraph.cycleGraph 5 ↪g H) {x y : V}
    (hx : ∀ i : Fin 5, f i ≠ x) (hy : ∀ i : Fin 5, f i ≠ y) (hxy : x ≠ y)
    (hxS : ∀ i : Fin 5, H.Adj x (f i) ↔ i = 0)
    (hyS : ∀ i : Fin 5, H.Adj y (f i) ↔ i = 1) (hxy_adj : H.Adj x y) : False :=
  not_c5_ext (k := 2) hT1 f ![x, y] (fun r ↦ by fin_cases r; exacts [hx, hy]) (inj2 hxy)
    (fun a b _ ↦ by fin_cases a <;> fin_cases b <;> decide)
    (fun r i ↦ by
      fin_cases r <;> dsimp
      · rw [H.adj_comm, hxS]; fin_cases i <;> decide
      · rw [H.adj_comm, hyS]; fin_cases i <;> decide)
    (fun r s h ↦ by
      fin_cases r <;> fin_cases s <;> dsimp
      · exact absurd h (by decide)
      · exact iff_of_true (by decide) hxy_adj
      · exact absurd h (by decide)
      · exact absurd h (by decide))

/-- Exclusion of a `{0, 2}`-neighbor of `C_5` together with a pendant at `3` via `T_3, T_4`. -/
theorem not_T34_of_two_one {V : Type*} {H : SimpleGraph V}
    (hT3 : IsEmpty (graphT3 ↪g H)) (hT4 : IsEmpty (graphT4 ↪g H))
    (f : SimpleGraph.cycleGraph 5 ↪g H) {x y : V}
    (hx : ∀ i : Fin 5, f i ≠ x) (hy : ∀ i : Fin 5, f i ≠ y) (hxy : x ≠ y)
    (hxS : ∀ i : Fin 5, H.Adj x (f i) ↔ i = 0 ∨ i = 2)
    (hyS : ∀ i : Fin 5, H.Adj y (f i) ↔ i = 3) : False := by
  by_cases hxy_adj : H.Adj x y
  · exact not_c5_ext (k := 2) hT3 f ![x, y] (fun r ↦ by fin_cases r; exacts [hx, hy])
      (inj2 hxy) (fun a b _ ↦ by fin_cases a <;> fin_cases b <;> decide)
      (fun r i ↦ by
        fin_cases r <;> dsimp
        · rw [H.adj_comm, hxS]; fin_cases i <;> decide
        · rw [H.adj_comm, hyS]; fin_cases i <;> decide)
      (fun r s h ↦ by
        fin_cases r <;> fin_cases s <;> dsimp
        · exact absurd h (by decide)
        · exact iff_of_true (by decide) hxy_adj
        · exact absurd h (by decide)
        · exact absurd h (by decide))
  · exact not_c5_ext (k := 2) hT4 f ![x, y] (fun r ↦ by fin_cases r; exacts [hx, hy])
      (inj2 hxy) (fun a b _ ↦ by fin_cases a <;> fin_cases b <;> decide)
      (fun r i ↦ by
        fin_cases r <;> dsimp
        · rw [H.adj_comm, hxS]; fin_cases i <;> decide
        · rw [H.adj_comm, hyS]; fin_cases i <;> decide)
      (fun r s h ↦ by
        fin_cases r <;> fin_cases s <;> dsimp
        · exact absurd h (by decide)
        · exact iff_of_false (by decide) hxy_adj
        · exact absurd h (by decide)
        · exact absurd h (by decide))

/-- Exclusion of four pendants attached to the same vertex of a `C_5` via `H_1`. -/
theorem not_H1_of_four_pendants {V : Type*} {H : SimpleGraph V}
    (hH1 : IsEmpty (graphH1 ↪g H)) (hcf : H.CliqueFree 3) (f : SimpleGraph.cycleGraph 5 ↪g H)
    {z : Fin 4 → V} (hz : ∀ k : Fin 4, ∀ i : Fin 5, f i ≠ z k) (hz_inj : Function.Injective z)
    (hzS : ∀ k : Fin 4, ∀ i : Fin 5, H.Adj (z k) (f i) ↔ i = 0) : False :=
  not_c5_ext (k := 4) hH1 f z hz hz_inj (fun a b _ ↦ by fin_cases a <;> fin_cases b <;> decide)
    (fun r i ↦ by rw [H.adj_comm, hzS]; fin_cases r <;> fin_cases i <;> decide)
    (fun r s _ ↦ iff_of_false (by fin_cases r <;> fin_cases s <;> decide) fun h ↦
      not_tri hcf ((hzS r 0).mpr rfl) ((hzS s 0).mpr rfl).symm h)

/-- Unconditional exclusion of `L_3` for every spectral extremal graph `G` of even size
`m ≥ 258`. -/
theorem isEmpty_embedding_graphL3_of_isSpectralExtremal {V : Type*} [Fintype V] {m : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (hm_even : Even m) (hm : 258 ≤ m)
    (hG : IsSpectralExtremal m G) : IsEmpty (graphL3 ↪g G) := by
  classical
  refine ⟨fun e ↦ ?_⟩
  let H := nonIsolatedInduce G
  have hH_ext : IsSpectralExtremal m H := (isSpectralExtremal_nonIsolatedInduce_iff G m).mpr hG
  have hH_conn := nonIsolatedInduce_connected_of_isSpectralExtremal hm_even (by omega) hG
  have hH_tri :=
    (isTriangleFreeNonBipartiteOfSize_iff m H).mp ((isSpectralExtremal_iff m H).mp hH_ext).1
  rcases hH_tri with ⟨hcf, _, hm_eq⟩
  have hwin := isSpectralExtremal_spectral_window hm_even hm hH_ext
  obtain ⟨hH1, hH2, hH3⟩ := lem_H123 hm_even hm hH_ext
  obtain ⟨hT1, _, hT3, hT4⟩ := lem_T1234 hm_even hm hH_ext
  obtain ⟨hJ1, hJ2, hJ3, _⟩ := lem_J1234 hm_even hm hH_ext
  obtain ⟨hL1, _, hL4⟩ := lem_L124 hm_even hm hH_ext
  have he_noniso : ∀ i : Fin 8, e i ∈ nonIsolatedSet G := fun i ↦ by
    obtain ⟨j, hij⟩ := (by decide : ∀ k : Fin 8, ∃ j : Fin 8, graphL3.Adj k j) i
    exact mem_nonIsolatedSet_of_adj (e.map_rel_iff.mpr hij)
  let eH : graphL3 ↪g H :=
    ⟨⟨fun i ↦ ⟨e i, he_noniso i⟩, fun a b h ↦ e.injective (Subtype.ext_iff.mp h)⟩,
      fun {a b} ↦ e.map_rel_iff⟩
  let ι : Fin 5 ↪ Fin 8 := Fin.castLEEmb (by decide : 5 ≤ 8)
  let f : SimpleGraph.cycleGraph 5 ↪g H :=
    ⟨⟨fun i ↦ eH (ι i), fun a b h ↦ ι.injective (eH.injective h)⟩,
      fun {a b} ↦ by
        change H.Adj (eH (ι a)) (eH (ι b)) ↔ (SimpleGraph.cycleGraph 5).Adj a b
        rw [eH.map_rel_iff]; fin_cases a <;> fin_cases b <;> decide⟩
  let v₀ := eH 5; let v₁ := eH 6; let z₀ := eH 7
  have hv₀_f : ∀ i : Fin 5, f i ≠ v₀ := fun i h ↦
    absurd (eH.injective h) (by fin_cases i <;> decide)
  have hv₁_f : ∀ i : Fin 5, f i ≠ v₁ := fun i h ↦
    absurd (eH.injective h) (by fin_cases i <;> decide)
  have hz₀_f : ∀ i : Fin 5, f i ≠ z₀ := fun i h ↦
    absurd (eH.injective h) (by fin_cases i <;> decide)
  have hv₀S : ∀ i : Fin 5, H.Adj v₀ (f i) ↔ i = 0 ∨ i = 2 := fun i ↦ by
    change H.Adj (eH 5) (eH (ι i)) ↔ _; rw [eH.map_rel_iff]; fin_cases i <;> decide
  have hv₁S : ∀ i : Fin 5, H.Adj v₁ (f i) ↔ i = 1 ∨ i = 3 := fun i ↦ by
    change H.Adj (eH 6) (eH (ι i)) ↔ _; rw [eH.map_rel_iff]; fin_cases i <;> decide
  have hz₀S : ∀ i : Fin 5, H.Adj z₀ (f i) ↔ i = 1 := fun i ↦ by
    change H.Adj (eH 7) (eH (ι i)) ↔ _; rw [eH.map_rel_iff]; fin_cases i <;> decide
  have hno_dist2 : ∀ w : nonIsolatedSet G, (∀ i : Fin 5, f i ≠ w) → ∃ i : Fin 5, H.Adj w (f i) :=
    fun w hw ↦ by
      by_contra! hwS
      obtain ⟨v, hv_f, hvS_ex, hwv⟩ :=
        ((claim_4_2_dist_le_two_and_at_most_one_dist_two hm_even hm hG f).2.1 w hw).resolve_left
          fun ⟨i, hi⟩ ↦ hwS i hi
      obtain ⟨k, hk⟩ := c5_dist_two_neighbor_deg2 hcf hJ1 f hw hv_f hwS hwv hvS_ex
      have hk' : ∀ j : Fin 5, H.Adj v (f j) ↔ j - k = 0 ∨ j - k = 2 := fun j ↦ by
        simpa using hk (j - k)
      fin_cases k
      · obtain ⟨f', hf'⟩ := c5_rev_emb f 3
        have hvv1 : v ≠ v₁ := fun h ↦ by
          subst h; exact absurd ((hv₁S 0).mp ((hk 0).mpr (Or.inl rfl))) (by decide)
        exact not_S13_dist2 hcf hH2 hL4 f' (fun i ↦ by rw [hf']; exact hv₁_f _)
          (fun i ↦ by rw [hf']; exact hv_f _) (fun i ↦ by rw [hf']; exact hw _)
          (fun i ↦ by rw [hf']; exact hwS _) hvv1.symm hwv
          (fun i ↦ by rw [hf', hv₁S]; fin_cases i <;> decide)
          (fun i ↦ by rw [hf', hk']; fin_cases i <;> decide)
      · have hv0v : v₀ ≠ v := fun h ↦ by
          subst h; exact absurd ((hv₀S 1).mp ((hk' 1).mpr (by decide))) (by decide)
        exact not_S13_dist2 hcf hH2 hL4 f hv₀_f hv_f hw hwS hv0v hwv hv₀S
          (fun i ↦ by rw [hk']; fin_cases i <;> decide)
      · have hv0v : v₀ ≠ v := fun h ↦ by
          subst h; exact absurd ((hv₀S 4).mp ((hk' 4).mpr (by decide))) (by decide)
        exact not_H3_of_two hH3 hcf f hv₀_f hv_f hv0v hv₀S
          (fun i ↦ by rw [hk']; fin_cases i <;> decide)
      · obtain ⟨f', hf'⟩ := c5_rev_emb f 2
        have hv0v : v₀ ≠ v := fun h ↦ by
          subst h; exact absurd ((hv₀S 3).mp ((hk' 3).mpr (by decide))) (by decide)
        exact not_H3_of_two hH3 hcf f' (fun i ↦ by rw [hf']; exact hv₀_f _)
          (fun i ↦ by rw [hf']; exact hv_f _) hv0v
          (fun i ↦ by rw [hf', hv₀S]; fin_cases i <;> decide)
          (fun i ↦ by rw [hf', hk']; fin_cases i <;> decide)
      · obtain ⟨f', hf'⟩ := c5_rev_emb f 3
        have hv₁v : v₁ ≠ v := fun h ↦ by
          subst h; exact absurd ((hv₁S 4).mp ((hk' 4).mpr (by decide))) (by decide)
        exact not_H3_of_two hH3 hcf f' (fun i ↦ by rw [hf']; exact hv₁_f _)
          (fun i ↦ by rw [hf']; exact hv_f _) hv₁v
          (fun i ↦ by rw [hf', hv₁S]; fin_cases i <;> decide)
          (fun i ↦ by rw [hf', hk']; fin_cases i <;> decide)
  let N₀₂ : Finset (nonIsolatedSet G) := Finset.univ.filter fun w ↦
    (∀ i : Fin 5, f i ≠ w) ∧ (∀ i : Fin 5, H.Adj w (f i) ↔ i = 0 ∨ i = 2)
  let N₁₃ : Finset (nonIsolatedSet G) := Finset.univ.filter fun w ↦
    (∀ i : Fin 5, f i ≠ w) ∧ (∀ i : Fin 5, H.Adj w (f i) ↔ i = 1 ∨ i = 3)
  let Z₁ : Finset (nonIsolatedSet G) := Finset.univ.filter fun w ↦
    (∀ i : Fin 5, f i ≠ w) ∧ (∀ i : Fin 5, H.Adj w (f i) ↔ i = 1)
  let Z₂ : Finset (nonIsolatedSet G) := Finset.univ.filter fun w ↦
    (∀ i : Fin 5, f i ≠ w) ∧ (∀ i : Fin 5, H.Adj w (f i) ↔ i = 2)
  have hclass : ∀ w : nonIsolatedSet G,
      (∃ i : Fin 5, f i = w) ∨ w ∈ N₀₂ ∨ w ∈ N₁₃ ∨ w ∈ Z₁ ∨ w ∈ Z₂ := fun w ↦ by
    by_cases hwS : ∃ i : Fin 5, f i = w
    · exact Or.inl hwS
    · push Not at hwS
      rcases c5_nbr_class hcf f (v := w) with h0 | ⟨k, hk⟩ | ⟨k, hk⟩
      · obtain ⟨i, hi⟩ := hno_dist2 w hwS; exact absurd hi (h0 i)
      · have hk' : ∀ j : Fin 5, H.Adj w (f j) ↔ j - k = 0 := fun j ↦ by simpa using hk (j - k)
        fin_cases k
        · obtain ⟨f', hf'⟩ := c5_rev_emb f 3
          exact absurd (not_T34_of_two_one hT3 hT4 f' (fun i ↦ by rw [hf']; exact hv₁_f _)
            (fun i ↦ by rw [hf']; exact hwS _) (fun h ↦ by
              subst h; exact absurd ((hv₁S 0).mp ((hk' 0).mpr rfl)) (by decide))
            (fun i ↦ by rw [hf', hv₁S]; fin_cases i <;> decide)
            (fun i ↦ by rw [hf', hk']; fin_cases i <;> decide)) False.elim
        · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hwS, fun i ↦ by rw [hk']; fin_cases i <;> decide⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hwS, fun i ↦ by rw [hk']; fin_cases i <;> decide⟩))))
        · exact absurd (not_T34_of_two_one hT3 hT4 f hv₀_f hwS (fun h ↦ by
              subst h; exact absurd ((hv₀S 3).mp ((hk' 3).mpr (by decide))) (by decide))
            hv₀S (fun i ↦ by rw [hk']; fin_cases i <;> decide)) False.elim
        · obtain ⟨f', hf'⟩ := c5_rev_emb f 2
          exact absurd (not_T34_of_two_one hT3 hT4 f' (fun i ↦ by rw [hf']; exact hv₀_f _)
            (fun i ↦ by rw [hf']; exact hwS _) (fun h ↦ by
              subst h; exact absurd ((hv₀S 4).mp ((hk' 4).mpr (by decide))) (by decide))
            (fun i ↦ by rw [hf', hv₀S]; fin_cases i <;> decide)
            (fun i ↦ by rw [hf', hk']; fin_cases i <;> decide)) False.elim
      · have hk' : ∀ j : Fin 5, H.Adj w (f j) ↔ j - k = 0 ∨ j - k = 2 := fun j ↦ by
          simpa using hk (j - k)
        fin_cases k
        · exact Or.inr (Or.inl (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hwS, fun i ↦ by rw [hk']; fin_cases i <;> decide⟩))
        · exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hwS, fun i ↦ by rw [hk']; fin_cases i <;> decide⟩)))
        · exact absurd (not_H3_of_two hH3 hcf f hv₀_f hwS (fun h ↦ by
              subst h; exact absurd ((hv₀S 4).mp ((hk' 4).mpr (by decide))) (by decide))
            hv₀S (fun i ↦ by rw [hk']; fin_cases i <;> decide)) False.elim
        · obtain ⟨f', hf'⟩ := c5_rev_emb f 2
          exact absurd (not_H3_of_two hH3 hcf f' (fun i ↦ by rw [hf']; exact hv₀_f _)
            (fun i ↦ by rw [hf']; exact hwS _) (fun h ↦ by
              subst h; exact absurd ((hv₀S 3).mp ((hk' 3).mpr (by decide))) (by decide))
            (fun i ↦ by rw [hf', hv₀S]; fin_cases i <;> decide)
            (fun i ↦ by rw [hf', hk']; fin_cases i <;> decide)) False.elim
        · obtain ⟨f', hf'⟩ := c5_rev_emb f 3
          exact absurd (not_H3_of_two hH3 hcf f' (fun i ↦ by rw [hf']; exact hv₁_f _)
            (fun i ↦ by rw [hf']; exact hwS _) (fun h ↦ by
              subst h; exact absurd ((hv₁S 4).mp ((hk' 4).mpr (by decide))) (by decide))
            (fun i ↦ by rw [hf', hv₁S]; fin_cases i <;> decide)
            (fun i ↦ by rw [hf', hk']; fin_cases i <;> decide)) False.elim
  let A₁ : Finset (nonIsolatedSet G) := insert (f 1) N₀₂
  let B₁ : Finset (nonIsolatedSet G) := insert (f 2) N₁₃
  have hv0_N02 : v₀ ∈ N₀₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀_f, hv₀S⟩
  have hv1_N13 : v₁ ∈ N₁₃ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₁_f, hv₁S⟩
  have hz0_Z1 : z₀ ∈ Z₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz₀_f, hz₀S⟩
  have hA1_card : 2 ≤ A₁.card := by
    rw [Finset.card_insert_of_notMem (fun h ↦ (Finset.mem_filter.mp h).2.1 1 rfl)]
    have := Finset.card_pos.mpr ⟨v₀, hv0_N02⟩; omega
  have hB1_card : 2 ≤ B₁.card := by
    rw [Finset.card_insert_of_notMem (fun h ↦ (Finset.mem_filter.mp h).2.1 2 rfl)]
    have := Finset.card_pos.mpr ⟨v₁, hv1_N13⟩; omega
  have hk1_card : Z₁.card ≤ 3 := by
    by_contra! hZ4
    obtain ⟨S4, hS4_sub, hS4_card⟩ := Finset.exists_subset_card_eq (show 4 ≤ Z₁.card by omega)
    let e4 := (Finset.equivFinOfCardEq hS4_card).symm
    obtain ⟨f', hf'⟩ := c5_shift_emb f 1
    exact not_H1_of_four_pendants hH1 hcf f'
      (fun k i ↦ by rw [hf']; exact (Finset.mem_filter.mp (hS4_sub (e4 k).2)).2.1 _)
      (fun a b h ↦ e4.injective (Subtype.ext h))
      (fun k i ↦ by rw [hf', (Finset.mem_filter.mp (hS4_sub (e4 k).2)).2.2]; fin_cases i <;> decide)
  have hk2_card : Z₂.card ≤ 3 := by
    by_contra! hZ4
    obtain ⟨S4, hS4_sub, hS4_card⟩ := Finset.exists_subset_card_eq (show 4 ≤ Z₂.card by omega)
    let e4 := (Finset.equivFinOfCardEq hS4_card).symm
    obtain ⟨f', hf'⟩ := c5_shift_emb f 2
    exact not_H1_of_four_pendants hH1 hcf f'
      (fun k i ↦ by rw [hf']; exact (Finset.mem_filter.mp (hS4_sub (e4 k).2)).2.1 _)
      (fun a b h ↦ e4.injective (Subtype.ext h))
      (fun k i ↦ by rw [hf', (Finset.mem_filter.mp (hS4_sub (e4 k).2)).2.2]; fin_cases i <;> decide)
  have hk12_pos : 1 ≤ Z₁.card + Z₂.card := by
    have := Finset.card_pos.mpr ⟨z₀, hz0_Z1⟩; omega
  have hN02_N13 : ∀ x ∈ N₀₂, ∀ y ∈ N₁₃, H.Adj x y := fun x hx y hy ↦ by
    have hx' := (Finset.mem_filter.mp hx).2; have hy' := (Finset.mem_filter.mp hy).2
    have hxy : x ≠ y := fun h ↦ by
      subst h; exact absurd ((hy'.2 0).mp ((hx'.2 0).mpr (Or.inl rfl))) (by decide)
    exact adj_of_not_H2 hH2 f hx'.1 hy'.1 hxy hx'.2 hy'.2
  have hA1_adj_B1 : ∀ x ∈ A₁, ∀ y ∈ B₁, H.Adj x y := fun x hx y hy ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hxN <;> rcases Finset.mem_insert.mp hy with rfl | hyN
    · exact f.map_rel_iff.mpr (by decide)
    · exact (((Finset.mem_filter.mp hyN).2.2 1).mpr (Or.inl rfl)).symm
    · exact ((Finset.mem_filter.mp hxN).2.2 2).mpr (Or.inr rfl)
    · exact hN02_N13 x hxN y hyN
  have hZ1_N02 : ∀ x ∈ N₀₂, ∀ z ∈ Z₁, H.Adj x z := fun x hx z hz ↦ by
    by_contra hnxz
    have hx' := (Finset.mem_filter.mp hx).2; have hz' := (Finset.mem_filter.mp hz).2
    have hxv1 : H.Adj x v₁ := hN02_N13 x hx v₁ hv1_N13
    have hxz_ne : x ≠ z := fun h ↦ by
      subst h; exact absurd ((hz'.2 0).mp ((hx'.2 0).mpr (Or.inl rfl))) (by decide)
    have hv1z_ne : v₁ ≠ z := fun h ↦ by
      subst h; exact absurd ((hz'.2 3).mp ((hv₁S 3).mpr (Or.inr rfl))) (by decide)
    have hnv1z : ¬ H.Adj v₁ z := fun h ↦
      not_tri hcf ((hv₁S 1).mpr (Or.inl rfl)) ((hz'.2 1).mpr rfl).symm h
    exact not_L4_of_nonadj hL4 f hx'.1 hv₁_f hz'.1 hxv1.ne hxz_ne hv1z_ne hx'.2 hv₁S hxv1 hz'.2
      hnxz hnv1z
  have hZ2_N13 : ∀ y ∈ N₁₃, ∀ z ∈ Z₂, H.Adj y z := fun y hy z hz ↦ by
    by_contra hnyz
    have hy' := (Finset.mem_filter.mp hy).2; have hz' := (Finset.mem_filter.mp hz).2
    have hv0y : H.Adj v₀ y := hN02_N13 v₀ hv0_N02 y hy
    have hyz_ne : y ≠ z := fun h ↦ by
      subst h; exact absurd ((hz'.2 1).mp ((hy'.2 1).mpr (Or.inl rfl))) (by decide)
    have hv0z_ne : v₀ ≠ z := fun h ↦ by
      subst h; exact absurd ((hz'.2 0).mp ((hv₀S 0).mpr (Or.inl rfl))) (by decide)
    have hnv0z : ¬ H.Adj v₀ z := fun h ↦
      not_tri hcf ((hv₀S 2).mpr (Or.inr rfl)) ((hz'.2 2).mpr rfl).symm h
    obtain ⟨f', hf'⟩ := c5_rev_emb f 3
    exact not_L4_of_nonadj hL4 f' (fun i ↦ by rw [hf']; exact hy'.1 _)
      (fun i ↦ by rw [hf']; exact hv₀_f _) (fun i ↦ by rw [hf']; exact hz'.1 _)
      hv0y.ne' hyz_ne hv0z_ne
      (fun i ↦ by rw [hf', hy'.2]; fin_cases i <;> decide)
      (fun i ↦ by rw [hf', hv₀S]; fin_cases i <;> decide) hv0y.symm
      (fun i ↦ by rw [hf', hz'.2]; fin_cases i <;> decide) hnyz hnv0z
  have hA1_adj_Z1 : ∀ x ∈ A₁, ∀ z ∈ Z₁, H.Adj x z := fun x hx z hz ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hxN
    · exact ((Finset.mem_filter.mp hz).2.2 1).mpr rfl |>.symm
    · exact hZ1_N02 x hxN z hz
  have hB1_adj_Z2 : ∀ y ∈ B₁, ∀ z ∈ Z₂, H.Adj y z := fun y hy z hz ↦ by
    rcases Finset.mem_insert.mp hy with rfl | hyN
    · exact ((Finset.mem_filter.mp hz).2.2 2).mpr rfl |>.symm
    · exact hZ2_N13 y hyN z hz
  have h_a0A1 : ∀ x ∈ A₁, ¬ H.Adj (f 3) x := fun x hx hadj ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hxN
    · exact absurd (f.map_rel_iff.mp hadj) (by decide)
    · exact absurd (((Finset.mem_filter.mp hxN).2.2 3).mp hadj.symm) (by decide)
  have h_b0B1 : ∀ y ∈ B₁, ¬ H.Adj (f 0) y := fun y hy hadj ↦ by
    rcases Finset.mem_insert.mp hy with rfl | hyN
    · exact absurd (f.map_rel_iff.mp hadj) (by decide)
    · exact absurd (((Finset.mem_filter.mp hyN).2.2 0).mp hadj.symm) (by decide)
  have h_sA1 : ∀ x ∈ A₁, ¬ H.Adj (f 4) x := fun x hx hadj ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hxN
    · exact absurd (f.map_rel_iff.mp hadj) (by decide)
    · exact absurd (((Finset.mem_filter.mp hxN).2.2 4).mp hadj.symm) (by decide)
  have h_sB1 : ∀ y ∈ B₁, ¬ H.Adj (f 4) y := fun y hy hadj ↦ by
    rcases Finset.mem_insert.mp hy with rfl | hyN
    · exact absurd (f.map_rel_iff.mp hadj) (by decide)
    · exact absurd (((Finset.mem_filter.mp hyN).2.2 4).mp hadj.symm) (by decide)
  have h_A1A1 : ∀ x₁ ∈ A₁, ∀ x₂ ∈ A₁, ¬ H.Adj x₁ x₂ := fun x₁ hx₁ x₂ hx₂ hadj ↦ by
    have hb0A1 : ∀ x ∈ A₁, H.Adj (f 0) x := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hxN
      · exact f.map_rel_iff.mpr (by decide)
      · exact ((Finset.mem_filter.mp hxN).2.2 0).mpr (Or.inl rfl) |>.symm
    exact not_tri hcf (hb0A1 x₁ hx₁) hadj (hb0A1 x₂ hx₂)
  have h_B1B1 : ∀ y₁ ∈ B₁, ∀ y₂ ∈ B₁, ¬ H.Adj y₁ y₂ := fun y₁ hy₁ y₂ hy₂ hadj ↦ by
    have ha0B1 : ∀ y ∈ B₁, H.Adj (f 3) y := fun y hy ↦ by
      rcases Finset.mem_insert.mp hy with rfl | hyN
      · exact f.map_rel_iff.mpr (by decide)
      · exact ((Finset.mem_filter.mp hyN).2.2 3).mpr (Or.inr rfl) |>.symm
    exact not_tri hcf (ha0B1 y₁ hy₁) hadj (ha0B1 y₂ hy₂)
  have h_A1Z2 : ∀ x ∈ A₁, ∀ z ∈ Z₂, ¬ H.Adj x z := fun x hx z hz hadj ↦ by
    have hz2 := ((Finset.mem_filter.mp hz).2.2 2).mpr rfl
    rcases Finset.mem_insert.mp hx with rfl | hxN
    · exact absurd ((Finset.mem_filter.mp hz).2.2 1 |>.mp hadj.symm) (by decide)
    · exact not_tri hcf (((Finset.mem_filter.mp hxN).2.2 2).mpr (Or.inr rfl)) hz2.symm hadj
  have h_B1Z1 : ∀ y ∈ B₁, ∀ z ∈ Z₁, ¬ H.Adj y z := fun y hy z hz hadj ↦ by
    have hz1 := ((Finset.mem_filter.mp hz).2.2 1).mpr rfl
    rcases Finset.mem_insert.mp hy with rfl | hyN
    · exact absurd ((Finset.mem_filter.mp hz).2.2 2 |>.mp hadj.symm) (by decide)
    · exact not_tri hcf (((Finset.mem_filter.mp hyN).2.2 1).mpr (Or.inl rfl)) hz1.symm hadj
  have h_Z1Z2 : ∀ z₁ ∈ Z₁, ∀ z₂ ∈ Z₂, ¬ H.Adj z₁ z₂ := fun z₁ hz₁ z₂ hz₂ hadj ↦ by
    have h1 := (Finset.mem_filter.mp hz₁).2; have h2 := (Finset.mem_filter.mp hz₂).2
    obtain ⟨f', hf'⟩ := c5_shift_emb f 1
    exact not_T1_of_adj_pendants hT1 f' (fun i ↦ by rw [hf']; exact h1.1 _)
      (fun i ↦ by rw [hf']; exact h2.1 _) hadj.ne
      (fun i ↦ by rw [hf', h1.2]; fin_cases i <;> decide)
      (fun i ↦ by rw [hf', h2.2]; fin_cases i <;> decide) hadj
  have hdis_A1 : ∀ x ∈ A₁, x ≠ f 3 ∧ x ≠ f 0 ∧ x ≠ f 4 := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hxN
    · exact ⟨fun h ↦ absurd (f.injective h) (by decide),
        fun h ↦ absurd (f.injective h) (by decide), fun h ↦ absurd (f.injective h) (by decide)⟩
    · exact ⟨(Finset.mem_filter.mp hxN).2.1 3 |>.symm,
        (Finset.mem_filter.mp hxN).2.1 0 |>.symm, (Finset.mem_filter.mp hxN).2.1 4 |>.symm⟩
  have hdis_B1 : ∀ y ∈ B₁, y ≠ f 3 ∧ y ≠ f 0 ∧ y ≠ f 4 := fun y hy ↦ by
    rcases Finset.mem_insert.mp hy with rfl | hyN
    · exact ⟨fun h ↦ absurd (f.injective h) (by decide),
        fun h ↦ absurd (f.injective h) (by decide), fun h ↦ absurd (f.injective h) (by decide)⟩
    · exact ⟨(Finset.mem_filter.mp hyN).2.1 3 |>.symm,
        (Finset.mem_filter.mp hyN).2.1 0 |>.symm, (Finset.mem_filter.mp hyN).2.1 4 |>.symm⟩
  have hdis_Z1 : ∀ z ∈ Z₁, z ≠ f 3 ∧ z ≠ f 0 ∧ z ≠ f 4 := fun z hz ↦
    ⟨(Finset.mem_filter.mp hz).2.1 3 |>.symm, (Finset.mem_filter.mp hz).2.1 0 |>.symm,
     (Finset.mem_filter.mp hz).2.1 4 |>.symm⟩
  have hdis_Z2 : ∀ z ∈ Z₂, z ≠ f 3 ∧ z ≠ f 0 ∧ z ≠ f 4 := fun z hz ↦
    ⟨(Finset.mem_filter.mp hz).2.1 3 |>.symm, (Finset.mem_filter.mp hz).2.1 0 |>.symm,
     (Finset.mem_filter.mp hz).2.1 4 |>.symm⟩
  have hdis_AB : Disjoint A₁ B₁ := Finset.disjoint_left.mpr fun w hwA hwB ↦ by
    rcases Finset.mem_insert.mp hwA with rfl | hwN
    · rcases Finset.mem_insert.mp hwB with heq | hwN'
      · exact absurd (f.injective heq) (by decide)
      · exact (Finset.mem_filter.mp hwN').2.1 1 rfl
    · rcases Finset.mem_insert.mp hwB with rfl | hwN'
      · exact (Finset.mem_filter.mp hwN).2.1 2 rfl
      · exact absurd (((Finset.mem_filter.mp hwN').2.2 0).mp
          (((Finset.mem_filter.mp hwN).2.2 0).mpr (Or.inl rfl))) (by decide)
  have hdis_AZ1 : Disjoint A₁ Z₁ := Finset.disjoint_left.mpr fun w hwA hwZ ↦ by
    have hz' := (Finset.mem_filter.mp hwZ).2
    rcases Finset.mem_insert.mp hwA with rfl | hwN
    · exact hz'.1 1 rfl
    · exact absurd ((hz'.2 0).mp (((Finset.mem_filter.mp hwN).2.2 0).mpr (Or.inl rfl))) (by decide)
  have hdis_AZ2 : Disjoint A₁ Z₂ := Finset.disjoint_left.mpr fun w hwA hwZ ↦ by
    have hz' := (Finset.mem_filter.mp hwZ).2
    rcases Finset.mem_insert.mp hwA with rfl | hwN
    · exact hz'.1 1 rfl
    · exact absurd ((hz'.2 0).mp (((Finset.mem_filter.mp hwN).2.2 0).mpr (Or.inl rfl))) (by decide)
  have hdis_BZ1 : Disjoint B₁ Z₁ := Finset.disjoint_left.mpr fun w hwB hwZ ↦ by
    have hz' := (Finset.mem_filter.mp hwZ).2
    rcases Finset.mem_insert.mp hwB with rfl | hwN
    · exact hz'.1 2 rfl
    · exact absurd ((hz'.2 3).mp (((Finset.mem_filter.mp hwN).2.2 3).mpr (Or.inr rfl))) (by decide)
  have hdis_BZ2 : Disjoint B₁ Z₂ := Finset.disjoint_left.mpr fun w hwB hwZ ↦ by
    have hz' := (Finset.mem_filter.mp hwZ).2
    rcases Finset.mem_insert.mp hwB with rfl | hwN
    · exact hz'.1 2 rfl
    · exact absurd ((hz'.2 3).mp (((Finset.mem_filter.mp hwN).2.2 3).mpr (Or.inr rfl))) (by decide)
  have hdis_Z12 : Disjoint Z₁ Z₂ := Finset.disjoint_left.mpr fun w hw1 hw2 ↦
    absurd (((Finset.mem_filter.mp hw2).2.2 1).mp
      (((Finset.mem_filter.mp hw1).2.2 1).mpr rfl)) (by decide)
  have hcov : ∀ w : nonIsolatedSet G,
      w = f 3 ∨ w = f 0 ∨ w = f 4 ∨ w ∈ A₁ ∨ w ∈ B₁ ∨ w ∈ Z₁ ∨ w ∈ Z₂ := fun w ↦ by
    rcases hclass w with ⟨i, rfl⟩ | h | h | h | h
    · fin_cases i
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_insert_self _ _))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_insert_self _ _)))))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_insert_of_mem h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_insert_of_mem h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  have hm_sub12 :
      m = (A₁.card + 1) * (B₁.card + 1) + 1 + Z₁.card * A₁.card + Z₂.card * B₁.card := by
    let T := A₁ ∪ (B₁ ∪ (Z₁ ∪ Z₂))
    have ha0b0 : f 3 ≠ f 0 := fun h ↦ absurd (f.injective h) (by decide)
    have ha0s : f 3 ≠ f 4 := fun h ↦ absurd (f.injective h) (by decide)
    have hb0s : f 0 ≠ f 4 := fun h ↦ absurd (f.injective h) (by decide)
    have hda : Disjoint ({f 3} : Finset (nonIsolatedSet G)) ({f 0} ∪ ({f 4} ∪ T)) :=
      Finset.disjoint_singleton_left.mpr fun h ↦ by
        simp only [Finset.mem_union, Finset.mem_singleton, T] at h
        rcases h with he | he | h | h | h | h
        · exact ha0b0 he
        · exact ha0s he
        · exact (hdis_A1 (f 3) h).1 rfl
        · exact (hdis_B1 (f 3) h).1 rfl
        · exact (hdis_Z1 (f 3) h).1 rfl
        · exact (hdis_Z2 (f 3) h).1 rfl
    have hdb : Disjoint ({f 0} : Finset (nonIsolatedSet G)) ({f 4} ∪ T) :=
      Finset.disjoint_singleton_left.mpr fun h ↦ by
        simp only [Finset.mem_union, Finset.mem_singleton, T] at h
        rcases h with he | h | h | h | h
        · exact hb0s he
        · exact (hdis_A1 (f 0) h).2.1 rfl
        · exact (hdis_B1 (f 0) h).2.1 rfl
        · exact (hdis_Z1 (f 0) h).2.1 rfl
        · exact (hdis_Z2 (f 0) h).2.1 rfl
    have hds' : Disjoint ({f 4} : Finset (nonIsolatedSet G)) T :=
      Finset.disjoint_singleton_left.mpr fun h ↦ by
        simp only [Finset.mem_union, T] at h
        rcases h with h | h | h | h
        · exact (hdis_A1 (f 4) h).2.2 rfl
        · exact (hdis_B1 (f 4) h).2.2 rfl
        · exact (hdis_Z1 (f 4) h).2.2 rfl
        · exact (hdis_Z2 (f 4) h).2.2 rfl
    have hdA : Disjoint A₁ (B₁ ∪ (Z₁ ∪ Z₂)) := Finset.disjoint_union_right.mpr
      ⟨hdis_AB, Finset.disjoint_union_right.mpr ⟨hdis_AZ1, hdis_AZ2⟩⟩
    have hdB : Disjoint B₁ (Z₁ ∪ Z₂) := Finset.disjoint_union_right.mpr ⟨hdis_BZ1, hdis_BZ2⟩
    have hU : (Finset.univ : Finset (nonIsolatedSet G)) = {f 3} ∪ ({f 0} ∪ ({f 4} ∪ T)) := by
      ext w; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, true_iff, T]
      exact hcov w
    have hdeg_split : ∀ x : nonIsolatedSet G, H.degree x =
        (if H.Adj x (f 3) then 1 else 0) + (if H.Adj x (f 0) then 1 else 0) +
        (if H.Adj x (f 4) then 1 else 0) + (∑ w ∈ A₁, if H.Adj x w then 1 else 0) +
        (∑ w ∈ B₁, if H.Adj x w then 1 else 0) + (∑ w ∈ Z₁, if H.Adj x w then 1 else 0) +
        (∑ w ∈ Z₂, if H.Adj x w then 1 else 0) := fun x ↦ by
      rw [← H.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones]
      have hfilt : (∑ _ ∈ H.neighborFinset x, 1) =
          Finset.univ.sum (fun w ↦ if H.Adj x w then 1 else 0) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext w; simp [H.mem_neighborFinset]
      rw [hfilt, hU, Finset.sum_union hda, Finset.sum_union hdb, Finset.sum_union hds',
        Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton]
      dsimp only [T]
      rw [Finset.sum_union hdA, Finset.sum_union hdB, Finset.sum_union hdis_Z12]
      ring
    have hsum_0 : ∀ {x : nonIsolatedSet G} (S : Finset (nonIsolatedSet G)),
        (∀ w ∈ S, ¬ H.Adj x w) → (∑ w ∈ S, if H.Adj x w then 1 else 0) = 0 := fun _ h ↦
      Finset.sum_eq_zero fun w hw ↦ ite_eq_right (h w hw)
    have hsum_1 : ∀ {x : nonIsolatedSet G} (S : Finset (nonIsolatedSet G)),
        (∀ w ∈ S, H.Adj x w) → (∑ w ∈ S, if H.Adj x w then 1 else 0) = S.card := fun S h ↦ by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_congr rfl fun w hw ↦ ite_eq_left (h w hw)
    have hda0 : H.degree (f 3) = 1 + B₁.card := by
      rw [hdeg_split, ite_eq_right (H.loopless.irrefl _),
        ite_eq_right (fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)),
        ite_eq_left (f.map_rel_iff.mpr (by decide)), hsum_0 A₁ (h_a0A1),
        hsum_1 B₁ (fun y hy ↦ by
          rcases Finset.mem_insert.mp hy with rfl | hyN
          · exact f.map_rel_iff.mpr (by decide)
          · exact ((Finset.mem_filter.mp hyN).2.2 3).mpr (Or.inr rfl) |>.symm),
        hsum_0 Z₁ (fun z hz h ↦ absurd ((Finset.mem_filter.mp hz).2.2 3 |>.mp h.symm) (by decide)),
        hsum_0 Z₂ (fun z hz h ↦ absurd ((Finset.mem_filter.mp hz).2.2 3 |>.mp h.symm) (by decide))]
      omega
    have hdb0 : H.degree (f 0) = 1 + A₁.card := by
      rw [hdeg_split, ite_eq_right (fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)),
        ite_eq_right (H.loopless.irrefl _), ite_eq_left (f.map_rel_iff.mpr (by decide)),
        hsum_1 A₁ (fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hxN
          · exact f.map_rel_iff.mpr (by decide)
          · exact ((Finset.mem_filter.mp hxN).2.2 0).mpr (Or.inl rfl) |>.symm),
        hsum_0 B₁ h_b0B1,
        hsum_0 Z₁ (fun z hz h ↦ absurd ((Finset.mem_filter.mp hz).2.2 0 |>.mp h.symm) (by decide)),
        hsum_0 Z₂ (fun z hz h ↦ absurd ((Finset.mem_filter.mp hz).2.2 0 |>.mp h.symm) (by decide))]
      omega
    have hds4 : H.degree (f 4) = 2 := by
      rw [hdeg_split, ite_eq_left (f.map_rel_iff.mpr (by decide)),
        ite_eq_left (f.map_rel_iff.mpr (by decide)), ite_eq_right (H.loopless.irrefl _),
        hsum_0 A₁ h_sA1, hsum_0 B₁ h_sB1,
        hsum_0 Z₁ (fun z hz h ↦ absurd ((Finset.mem_filter.mp hz).2.2 4 |>.mp h.symm) (by decide)),
        hsum_0 Z₂ (fun z hz h ↦ absurd ((Finset.mem_filter.mp hz).2.2 4 |>.mp h.symm) (by decide))]
    have hdA1 : ∀ x ∈ A₁, H.degree x = 1 + B₁.card + Z₁.card := fun x hx ↦ by
      have hx0 : H.Adj x (f 0) := by
        rcases Finset.mem_insert.mp hx with rfl | hxN
        · exact f.map_rel_iff.mpr (by decide)
        · exact ((Finset.mem_filter.mp hxN).2.2 0).mpr (Or.inl rfl)
      rw [hdeg_split, ite_eq_right (fun h ↦ h_a0A1 x hx h.symm), ite_eq_left hx0,
        ite_eq_right (fun h ↦ h_sA1 x hx h.symm),
        hsum_0 A₁ (fun x' hx' ↦ h_A1A1 x hx x' hx'),
        hsum_1 B₁ (fun y hy ↦ hA1_adj_B1 x hx y hy),
        hsum_1 Z₁ (fun z hz ↦ hA1_adj_Z1 x hx z hz),
        hsum_0 Z₂ (fun z hz ↦ h_A1Z2 x hx z hz)]
      omega
    have hdB1 : ∀ y ∈ B₁, H.degree y = 1 + A₁.card + Z₂.card := fun y hy ↦ by
      have hy3 : H.Adj y (f 3) := by
        rcases Finset.mem_insert.mp hy with rfl | hyN
        · exact f.map_rel_iff.mpr (by decide)
        · exact ((Finset.mem_filter.mp hyN).2.2 3).mpr (Or.inr rfl)
      rw [hdeg_split, ite_eq_left hy3, ite_eq_right (fun h ↦ h_b0B1 y hy h.symm),
        ite_eq_right (fun h ↦ h_sB1 y hy h.symm),
        hsum_1 A₁ (fun x hx ↦ (hA1_adj_B1 x hx y hy).symm),
        hsum_0 B₁ (fun y' hy' ↦ h_B1B1 y hy y' hy'),
        hsum_0 Z₁ (fun z hz ↦ h_B1Z1 y hy z hz),
        hsum_1 Z₂ (fun z hz ↦ hB1_adj_Z2 y hy z hz)]
      omega
    have hdZ1 : ∀ z ∈ Z₁, H.degree z = A₁.card := fun z hz ↦ by
      have hz' := (Finset.mem_filter.mp hz).2
      rw [hdeg_split, ite_eq_right (fun h ↦ absurd ((hz'.2 3).mp h) (by decide)),
        ite_eq_right (fun h ↦ absurd ((hz'.2 0).mp h) (by decide)),
        ite_eq_right (fun h ↦ absurd ((hz'.2 4).mp h) (by decide)),
        hsum_1 A₁ (fun x hx ↦ (hA1_adj_Z1 x hx z hz).symm),
        hsum_0 B₁ (fun y hy h ↦ h_B1Z1 y hy z hz h.symm),
        hsum_0 Z₁ (fun z' hz'_mem h ↦ not_tri hcf ((hz'.2 1).mpr rfl)
          (((Finset.mem_filter.mp hz'_mem).2.2 1).mpr rfl).symm h),
        hsum_0 Z₂ (fun z₂ hz₂ ↦ h_Z1Z2 z hz z₂ hz₂)]
      omega
    have hdZ2 : ∀ z ∈ Z₂, H.degree z = B₁.card := fun z hz ↦ by
      have hz' := (Finset.mem_filter.mp hz).2
      rw [hdeg_split, ite_eq_right (fun h ↦ absurd ((hz'.2 3).mp h) (by decide)),
        ite_eq_right (fun h ↦ absurd ((hz'.2 0).mp h) (by decide)),
        ite_eq_right (fun h ↦ absurd ((hz'.2 4).mp h) (by decide)),
        hsum_0 A₁ (fun x hx h ↦ h_A1Z2 x hx z hz h.symm),
        hsum_1 B₁ (fun y hy ↦ (hB1_adj_Z2 y hy z hz).symm),
        hsum_0 Z₁ (fun z₁ hz₁ h ↦ h_Z1Z2 z₁ hz₁ z hz h.symm),
        hsum_0 Z₂ (fun z' hz'_mem h ↦ not_tri hcf ((hz'.2 2).mpr rfl)
          (((Finset.mem_filter.mp hz'_mem).2.2 2).mpr rfl).symm h)]
      omega
    have hsum := H.sum_degrees_eq_twice_card_edges
    change (Finset.univ.sum fun x ↦ H.degree x) = _ at hsum
    rw [hU, Finset.sum_union hda, Finset.sum_union hdb, Finset.sum_union hds',
      Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton] at hsum
    dsimp only [T] at hsum
    rw [Finset.sum_union hdA, Finset.sum_union hdB, Finset.sum_union hdis_Z12,
      hda0, hdb0, hds4, Finset.sum_congr rfl hdA1, Finset.sum_congr rfl hdB1,
      Finset.sum_congr rfl hdZ1, Finset.sum_congr rfl hdZ2,
      Finset.sum_const, Finset.sum_const, Finset.sum_const, Finset.sum_const,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hm_eq] at hsum
    nlinarith only [hsum]
  have hrho_lt : H.adjSpectralRadius < Real.sqrt ((m : ℝ) - 5 / 2) :=
    adjSpectralRadius_subcase12TwoSided_lt_sqrt hH_conn (f 3) (f 0) (f 4)
      (fun h ↦ absurd (f.injective h) (by decide))
      (fun h ↦ absurd (f.injective h) (by decide)) (fun h ↦ absurd (f.injective h) (by decide))
      hA1_card hB1_card hk1_card hk2_card hk12_pos hdis_A1 hdis_B1 hdis_Z1 hdis_Z2
      hdis_AB hdis_AZ1 hdis_AZ2 hdis_BZ1 hdis_BZ2 hdis_Z12 hcov
      (fun h ↦ absurd (f.map_rel_iff.mp h) (by decide))
      (f.map_rel_iff.mpr (by decide)) (f.map_rel_iff.mpr (by decide))
      h_a0A1 (fun y hy ↦ by
        rcases Finset.mem_insert.mp hy with rfl | hyN
        · exact f.map_rel_iff.mpr (by decide)
        · exact ((Finset.mem_filter.mp hyN).2.2 3).mpr (Or.inr rfl) |>.symm)
      (fun z hz h ↦ absurd ((Finset.mem_filter.mp hz).2.2 3 |>.mp h.symm) (by decide))
      (fun z hz h ↦ absurd ((Finset.mem_filter.mp hz).2.2 3 |>.mp h.symm) (by decide))
      (fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hxN
        · exact f.map_rel_iff.mpr (by decide)
        · exact ((Finset.mem_filter.mp hxN).2.2 0).mpr (Or.inl rfl) |>.symm)
      h_b0B1
      (fun z hz h ↦ absurd ((Finset.mem_filter.mp hz).2.2 0 |>.mp h.symm) (by decide))
      (fun z hz h ↦ absurd ((Finset.mem_filter.mp hz).2.2 0 |>.mp h.symm) (by decide))
      h_sA1 h_sB1
      (fun z hz h ↦ absurd ((Finset.mem_filter.mp hz).2.2 4 |>.mp h.symm) (by decide))
      (fun z hz h ↦ absurd ((Finset.mem_filter.mp hz).2.2 4 |>.mp h.symm) (by decide))
      h_A1A1 hA1_adj_B1 hA1_adj_Z1 h_A1Z2 h_B1B1 h_B1Z1 hB1_adj_Z2
      (fun z₁ hz₁ z₂ hz₂ h ↦ not_tri hcf ((Finset.mem_filter.mp hz₁).2.2 1 |>.mpr rfl)
        ((Finset.mem_filter.mp hz₂).2.2 1 |>.mpr rfl).symm h)
      h_Z1Z2
      (fun z₁ hz₁ z₂ hz₂ h ↦ not_tri hcf ((Finset.mem_filter.mp hz₁).2.2 2 |>.mpr rfl)
        ((Finset.mem_filter.mp hz₂).2.2 2 |>.mpr rfl).symm h)
      hm_sub12 hm
  exact hrho_lt.not_gt hwin.1

/-- Unconditional exclusion of `{L_1, L_2, L_3, L_4}` for every spectral extremal graph `G` of
even size `m ≥ 258`. -/
theorem lem_L1234 {V : Type*} [Fintype V] {m : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hm_even : Even m) (hm : 258 ≤ m) (hG : IsSpectralExtremal m G) :
    IsEmpty (graphL1 ↪g G) ∧ IsEmpty (graphL2 ↪g G) ∧
      IsEmpty (graphL3 ↪g G) ∧ IsEmpty (graphL4 ↪g G) :=
  let ⟨h1, h2, h4⟩ := lem_L124 hm_even hm hG
  ⟨h1, h2, isEmpty_embedding_graphL3_of_isSpectralExtremal hm_even hm hG, h4⟩

end Papers.arxiv_2304_00716
