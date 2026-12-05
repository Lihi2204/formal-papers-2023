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

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2304_00716.Defs
public import Papers.arxiv_2304_00716.ForbiddenDefs
import PaperLib.Combinatorics.SimpleGraph.Energy
import PaperLib.Combinatorics.SpectralGraph.TriangleCounting

/-!
# Spectral Forbidden-Subgraph Engine and Exclusion of Odd Cycles, $H_1..H_3$, and $T_1..T_4$

This module develops the cubic spectral auxiliary function $f(s, x) = (s + x) x^2$, the reusable
Cauchy-interlacing and Ning–Zhai triangle-counting exclusion engine for triangle-free graphs in
the spectral window $\sqrt{m - 5 / 2} < \rho(G) < \sqrt{m - 37 / 20}$ (`258 ≤ m`), and proves the
induced-subgraph exclusions for odd cycles $C_s$ (`Odd s`, `7 ≤ s`), the 8-vertex path $P_8$,
$H_1, H_2, H_3$, and $T_1, T_2, T_3, T_4$ (`arXiv:2304.00716v2`, under standard Lean axioms).

## Main declarations

* `Papers.arxiv_2304_00716.spectralCubic`, `Papers.arxiv_2304_00716.spectralCubic_ge_min`,
  `Papers.arxiv_2304_00716.spectralCubic_mono_nonneg`: cubic auxiliary function
  $f(s, x) = (s + x) x^2$ and its interval-minimum and monotonicity bounds.
* `Papers.arxiv_2304_00716.certify_pos_eigenvalue`,
  `Papers.arxiv_2304_00716.certify_neg_eigenvalue`,
  `Papers.arxiv_2304_00716.isEmpty_embedding_of_certified_eigenvalues`: integer
  diagonal-dominance certification and master Ning–Zhai + Cauchy-interlacing exclusion engine.
* `Papers.arxiv_2304_00716.isEmpty_embedding_cycleGraph_seven`,
  `Papers.arxiv_2304_00716.isEmpty_embedding_pathGraph_eight`,
  `Papers.arxiv_2304_00716.isEmpty_embedding_cycleGraph_of_odd_ge_seven`: exclusion of $C_7$,
  $P_8$, and every odd cycle $C_s$ with $s \ge 7$.
* `Papers.arxiv_2304_00716.isEmpty_embedding_graphH1` ..
  `Papers.arxiv_2304_00716.isEmpty_embedding_graphH123`,
  `Papers.arxiv_2304_00716.graphT3IsoGraphH2`,
  `Papers.arxiv_2304_00716.isEmpty_embedding_graphT1` ..
  `Papers.arxiv_2304_00716.isEmpty_embedding_graphT1234`: isomorphism $T_3 \cong H_2$ and
  exclusion of $H_1, H_2, H_3$ and $T_1, T_2, T_3, T_4$.

## Source correspondence

* Lemma 2.7 (`2023-11-29-non-bipartite_triangle-free.tex`, Section 2.1, lines 712–725):
  `spectralCubic`, `spectralCubic_ge_min`.
* Lemma 3.1 (`2023-11-29-non-bipartite_triangle-free.tex`, Section 3, lines 871–948):
  `isEmpty_embedding_cycleGraph_seven`, `isEmpty_embedding_pathGraph_eight`,
  `isEmpty_embedding_cycleGraph_of_odd_ge_seven`.
* Lemmas 3.2–3.3 and Appendix A (`2023-11-29-non-bipartite_triangle-free.tex`, Section 3,
  lines 957–985, and Appendix A, Proofs of Lemmas 3.2 and 3.3):
  `isEmpty_embedding_graphH1` .. `isEmpty_embedding_graphH123`, `graphT3IsoGraphH2`,
  `isEmpty_embedding_graphT1` .. `isEmpty_embedding_graphT1234`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_00716

open scoped Matrix

/-! ### Cubic spectral auxiliary function -/

/-- The cubic auxiliary function $f(s, x) = (s + x) x^2$ used to bound non-leading spectral terms
in the Ning–Zhai triangle-counting identity. -/
def spectralCubic (s x : ℝ) : ℝ := (s + x) * x ^ 2

theorem spectralCubic_def : spectralCubic = fun s x : ℝ ↦ (s + x) * x ^ 2 := by rfl

@[simp]
theorem spectralCubic_apply (s x : ℝ) : spectralCubic s x = (s + x) * x ^ 2 := by rfl

/-- Monotonicity of `spectralCubic s` on `[0, ∞)` when `0 ≤ s`. -/
theorem spectralCubic_mono_nonneg {s a x : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (hax : a ≤ x) :
    spectralCubic s a ≤ spectralCubic s x := by
  simp only [spectralCubic_apply]; nlinarith [sq_le_sq' (by linarith : -x ≤ a) hax, hs]

/-- On any nonpositive interval `[a, b]` (`a ≤ x ≤ b ≤ 0`), `spectralCubic s x` is bounded below
by `min (spectralCubic s a) (spectralCubic s b)`. -/
theorem spectralCubic_ge_min (s : ℝ) {a x b : ℝ} (hax : a ≤ x) (hxb : x ≤ b) (hb : b ≤ 0) :
    min (spectralCubic s a) (spectralCubic s b) ≤ spectralCubic s x := by
  simp only [spectralCubic_apply]
  rcases le_total (3 * x + 2 * s) 0 with hcase | hcase
  · refine (min_le_left _ _).trans ?_
    have hid : (s + x) * x ^ 2 - (s + a) * a ^ 2 =
        (x - a) * ((x - a) * (-a - x / 2) + (x + a) * (s + 3 * x / 2)) := by ring
    have h1 : 0 ≤ (x - a) * (-a - x / 2) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (x + a) * (s + 3 * x / 2) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    linarith [mul_nonneg (show 0 ≤ x - a by linarith) (add_nonneg h1 h2)]
  · refine (min_le_right _ _).trans ?_
    have hid : (s + x) * x ^ 2 - (s + b) * b ^ 2 =
        (b - x) * ((b - x) * (-b - x / 2) - (x + b) * (s + 3 * x / 2)) := by ring
    have h1 : 0 ≤ (b - x) * (-b - x / 2) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ -((x + b) * (s + 3 * x / 2)) :=
      neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    linarith [mul_nonneg (show 0 ≤ b - x by linarith) (show 0 ≤ (b - x) * (-b - x / 2) -
      (x + b) * (s + 3 * x / 2) by linarith)]

/-! ### Reusable forbidden induced subgraph engine -/

/-- Courant–Fischer integer diagonal-dominance lower certification at scale `10000` on `Fin k`:
certifies `(bound : ℝ) / 10000 ≤ λ_{r - 1}(H)`. -/
theorem certify_pos_eigenvalue {k r : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (bound : ℤ) (W : Matrix (Fin k) (Fin r) ℤ)
    (hdom : let Q : Matrix (Fin r) (Fin r) ℤ :=
        W.transpose * ((10000 : ℤ) • H.adjMatrix ℤ - bound • (1 : Matrix (Fin k) (Fin k) ℤ)) * W
      ∀ i : Fin r, ∑ j ∈ Finset.univ.erase i, |Q i j| < Q i i)
    (hr : 0 < r := by decide) (hrk : r ≤ k := by decide) :
    (bound : ℝ) / 10000 ≤ H.adjEigenvalues ⟨r - 1, by rw [Fintype.card_fin]; omega⟩ := by
  simpa using H.le_adjEigenvalues_of_int_diag_dominant hr (by simpa using hrk)
    (scale := 10000) (by decide) bound W hdom

/-- Courant–Fischer integer diagonal-dominance upper certification at scale `10000` on `Fin k`:
certifies `λ_{k - r}(H) ≤ -((q_num : ℝ) / 10000)`. -/
theorem certify_neg_eigenvalue {k r : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (q_num : ℤ) (W : Matrix (Fin k) (Fin r) ℤ)
    (hdom : let Q : Matrix (Fin r) (Fin r) ℤ :=
        W.transpose *
          (-((10000 : ℤ) • H.adjMatrix ℤ) + (-q_num) • (1 : Matrix (Fin k) (Fin k) ℤ)) * W
      ∀ i : Fin r, ∑ j ∈ Finset.univ.erase i, |Q i j| < Q i i)
    (hr : 0 < r := by decide) (hrk : r ≤ k := by decide) :
    H.adjEigenvalues ⟨k - r, by rw [Fintype.card_fin]; omega⟩ ≤ -((q_num : ℝ) / 10000) := by
  have h := H.adjEigenvalues_le_of_int_diag_dominant hr (by simpa using hrk)
    (scale := 10000) (by decide) (-q_num) W hdom
  have hidx : (⟨Fintype.card (Fin k) - r, by rw [Fintype.card_fin]; omega⟩ :
      Fin (Fintype.card (Fin k))) = ⟨k - r, by rw [Fintype.card_fin]; omega⟩ := by ext; simp
  rw [← hidx]; simpa [neg_div] using h

private lemma sum_four_blocks_le {n P Q : ℕ} (hn : P + Q + 2 ≤ n) (g : Fin n → ℝ)
    (hg : ∀ t, 0 ≤ g t) :
    g ⟨0, by omega⟩ + (∑ i : Fin P, g ⟨1 + i.1, by omega⟩) +
      (∑ j : Fin Q, g ⟨n - 1 - Q + j.1, by omega⟩) + g ⟨n - 1, by omega⟩ ≤ ∑ t : Fin n, g t := by
  let embFn : (Unit ⊕ Fin P) ⊕ (Fin Q ⊕ Unit) → Fin n
    | .inl (.inl ()) => ⟨0, by omega⟩
    | .inl (.inr i) => ⟨1 + i.1, by omega⟩
    | .inr (.inl j) => ⟨n - 1 - Q + j.1, by omega⟩
    | .inr (.inr ()) => ⟨n - 1, by omega⟩
  let emb : (Unit ⊕ Fin P) ⊕ (Fin Q ⊕ Unit) ↪ Fin n := ⟨embFn, fun a b hab ↦ by
    rcases a with (⟨⟩ | i) | (j | ⟨⟩) <;> rcases b with (⟨⟩ | i') | (j' | ⟨⟩) <;>
      simp only [embFn, Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff] at hab ⊢ <;> omega⟩
  have hsub : (Finset.univ.map emb).sum g ≤ ∑ t : Fin n, g t :=
    Finset.sum_le_univ_sum_of_nonneg hg
  rw [Finset.sum_map] at hsub
  have hexp : (∑ x : (Unit ⊕ Fin P) ⊕ (Fin Q ⊕ Unit), g (emb x)) =
      g ⟨0, by omega⟩ + (∑ i : Fin P, g ⟨1 + i.1, by omega⟩) +
        (∑ j : Fin Q, g ⟨n - 1 - Q + j.1, by omega⟩) + g ⟨n - 1, by omega⟩ := by
    simp only [Fintype.sum_sum_type, Fintype.sum_unique]
    change (g ⟨0, by omega⟩ + ∑ i : Fin P, g ⟨1 + i.1, by omega⟩) +
      ((∑ j : Fin Q, g ⟨n - 1 - Q + j.1, by omega⟩) + g ⟨n - 1, by omega⟩) = _
    ring
  linarith

private lemma sum_three_blocks_le_erase_zero {n P Q : ℕ} (hn : P + Q + 2 ≤ n) (g : Fin n → ℝ)
    (hg : ∀ t, 0 ≤ g t) :
    (∑ i : Fin P, g ⟨1 + i.1, by omega⟩) + (∑ j : Fin Q, g ⟨n - 1 - Q + j.1, by omega⟩) +
      g ⟨n - 1, by omega⟩ ≤ ∑ t ∈ Finset.univ.erase ⟨0, by omega⟩, g t := by
  linarith [sum_four_blocks_le hn g hg,
    Finset.add_sum_erase Finset.univ g (Finset.mem_univ (⟨0, by omega⟩ : Fin n))]

private lemma sum_three_elems_le {n : ℕ} {idx : Fin n} (h0 : 0 < idx.1) (h1 : idx.1 < n - 1)
    (g : Fin n → ℝ) (hg : ∀ t, 0 ≤ g t) :
    g ⟨0, by omega⟩ + g idx + g ⟨n - 1, by omega⟩ ≤ ∑ t : Fin n, g t := by
  let a0 : Fin n := ⟨0, by omega⟩
  let a2 : Fin n := ⟨n - 1, by omega⟩
  have hle := Finset.sum_le_univ_sum_of_nonneg (s := ({a0, idx, a2} : Finset (Fin n))) hg
  have h01 : a0 ≠ idx := fun h ↦ by have := congrArg Fin.val h; dsimp only [a0] at this; omega
  have h02 : a0 ≠ a2 := fun h ↦ by have := congrArg Fin.val h; dsimp only [a0, a2] at this; omega
  have h12 : idx ≠ a2 := fun h ↦ by have := congrArg Fin.val h; dsimp only [a2] at this; omega
  rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
    Finset.sum_singleton, ← add_assoc] at hle
  exact hle

private lemma sqrt_sub_five_halves_ge {m : ℕ} (hm : 258 ≤ m) :
    (799 / 50 : ℝ) ≤ Real.sqrt ((m : ℝ) - 5 / 2) := by
  have hmR : (258 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith

private lemma five_mul_sqrt_sub_bound {m : ℕ} (hm : 258 ≤ m) :
    5 * Real.sqrt ((m : ℝ) - 37 / 20) ≤ 5 * Real.sqrt ((m : ℝ) - 5 / 2) + 325 / 3196 := by
  set s := Real.sqrt ((m : ℝ) - 5 / 2)
  set u := Real.sqrt ((m : ℝ) - 37 / 20)
  have hmR : (258 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hs0 : (799 / 50 : ℝ) ≤ s := sqrt_sub_five_halves_ge hm
  have hsu : s ≤ u := Real.sqrt_le_sqrt (by linarith)
  have hs_sq : s ^ 2 = (m : ℝ) - 5 / 2 := Real.sq_sqrt (by linarith)
  have hu_sq : u ^ 2 = (m : ℝ) - 37 / 20 := Real.sq_sqrt (by linarith)
  have hdiff : (u - s) * (u + s) = 13 / 20 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left (show (799 / 25 : ℝ) ≤ u + s by linarith)
    (show 0 ≤ u - s by linarith)]

private lemma spectralCubic_ge_of_nonlast_neg {s q x : ℝ} (hs : (799 / 50 : ℝ) ≤ s)
    (hq0 : 0 ≤ q) (hq5 : q ≤ 5) (hxq : x ≤ -q) (hx2 : 2 * x ^ 2 ≤ s ^ 2 + 5) :
    q ^ 2 * s - q ^ 3 ≤ spectralCubic s x := by
  set a := -Real.sqrt ((s ^ 2 + 5) / 2)
  have ha_sq : a ^ 2 = (s ^ 2 + 5) / 2 := by
    simp only [a, neg_sq]; exact Real.sq_sqrt (by positivity)
  have hax : a ≤ x := by
    have hsq := Real.sqrt_le_sqrt (show (-x) ^ 2 ≤ (s ^ 2 + 5) / 2 by nlinarith)
    rw [Real.sqrt_sq (by linarith : 0 ≤ -x)] at hsq; simp only [a]; linarith
  have hsqrt_le : Real.sqrt ((s ^ 2 + 5) / 2) ≤ (18 / 25 : ℝ) * s :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hfa : q ^ 2 * s - q ^ 3 ≤ spectralCubic s a := by
    simp only [spectralCubic_apply, ha_sq]
    have hsa : (7 / 25 : ℝ) * s ≤ s + a := by simp only [a]; linarith
    have h1 : (7 / 25 : ℝ) * s * 127 ≤ (s + a) * ((s ^ 2 + 5) / 2) :=
      mul_le_mul hsa (by nlinarith) (by norm_num) (by linarith)
    nlinarith [show q ^ 2 ≤ 25 by nlinarith, show 0 ≤ q ^ 3 by positivity]
  have hfb : q ^ 2 * s - q ^ 3 ≤ spectralCubic s (-q) :=
    le_of_eq (by simp only [spectralCubic_apply]; ring)
  exact (le_min hfa hfb).trans (spectralCubic_ge_min s hax hxq (by linarith))

private lemma spectralCubic_ge_of_last_neg {s δ q x : ℝ} (hs : (799 / 50 : ℝ) ≤ s)
    (hδ0 : 0 < δ) (hq0 : 0 ≤ q) (hxq : x ≤ -q) (hx2 : x ^ 2 ≤ s ^ 2 - δ) (hql1 : δ / 2 ≤ q ^ 2)
    (hql2 : (δ / 2) * (799 / 50) ≤ q ^ 2 * (799 / 50) - q ^ 3) :
    (δ / 2) * s - δ ^ 2 / (799 / 25) ≤ spectralCubic s x := by
  have hsub_pos : 0 ≤ s ^ 2 - δ := (sq_nonneg x).trans hx2
  set r := Real.sqrt (s ^ 2 - δ)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _; have hr_sq : r ^ 2 = s ^ 2 - δ := Real.sq_sqrt hsub_pos
  have hrs : r ≤ s := by
    have h := Real.sqrt_le_sqrt (show s ^ 2 - δ ≤ s ^ 2 by linarith)
    rwa [Real.sqrt_sq (by linarith)] at h
  have hax : -r ≤ x := by
    have hsq := Real.sqrt_le_sqrt (show (-x) ^ 2 ≤ s ^ 2 - δ by nlinarith)
    rw [Real.sqrt_sq (by linarith : 0 ≤ -x)] at hsq; linarith
  have hfa : (δ / 2) * s - δ ^ 2 / (799 / 25) ≤ spectralCubic s (-r) := by
    simp only [spectralCubic_apply, neg_sq, hr_sq]
    have hdiff : (s - r) * (s + r) = δ := by nlinarith
    have hsr : δ ≤ (2 * s) * (s - r) := by
      linarith [mul_le_mul_of_nonneg_left (show s + r ≤ 2 * s by linarith)
        (show 0 ≤ s - r by linarith)]
    have hmul : δ * (s ^ 2 - δ) ≤ (2 * s) * ((s + -r) * (s ^ 2 - δ)) := by
      linarith [mul_le_mul_of_nonneg_right hsr hsub_pos]
    have hdiv1 : (δ / 2) * s - δ ^ 2 / (2 * s) ≤ (s + -r) * (s ^ 2 - δ) := by
      have hs_pos : 0 < 2 * s := by linarith
      rw [← sub_nonneg, show (s + -r) * (s ^ 2 - δ) - ((δ / 2) * s - δ ^ 2 / (2 * s)) =
          ((2 * s) * ((s + -r) * (s ^ 2 - δ)) - δ * (s ^ 2 - δ)) / (2 * s) by field_simp]
      exact div_nonneg (by linarith) hs_pos.le
    linarith [div_le_div_of_nonneg_left (sq_nonneg δ) (by norm_num : (0 : ℝ) < 799 / 25)
      (by linarith : (799 / 25 : ℝ) ≤ 2 * s)]
  have hfb : (δ / 2) * s - δ ^ 2 / (799 / 25) ≤ spectralCubic s (-q) := by
    simp only [spectralCubic_apply]
    have hlin : (δ / 2) * s ≤ q ^ 2 * s - q ^ 3 := by nlinarith
    linarith [show (s + -q) * (-q) ^ 2 = q ^ 2 * s - q ^ 3 by ring,
      div_nonneg (sq_nonneg δ) (show (0 : ℝ) ≤ 799 / 25 by norm_num)]
  exact (le_min hfa hfb).trans (spectralCubic_ge_min s hax hxq (by linarith))

/-- **Master Ning–Zhai and Cauchy-interlacing forbidden-subgraph engine**: if `H` is a finite
graph on `Fin k` with certified scale-`10000` positive eigenvalue lower bounds `p_num`,
non-last negative eigenvalue upper bounds `-(q_num j / 10000)` (`j : Fin Q`), and smallest
eigenvalue upper bound `-(qlast_num / 10000)` whose rational margin at `m = 258` is positive, then
no triangle-free graph `G` of size `m ≥ 258` with `√(m - 5 / 2) < ρ(G) < √(m - 37 / 20)` contains
`H` as an induced subgraph. -/
theorem isEmpty_embedding_of_certified_eigenvalues {V : Type*} [Fintype V] {m : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    (hm_eq : G.edgeFinset.card = m) (hm : 258 ≤ m)
    (hlo : Real.sqrt ((m : ℝ) - 5 / 2) < G.adjSpectralRadius)
    (hhi : G.adjSpectralRadius < Real.sqrt ((m : ℝ) - 37 / 20))
    {k P Q : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] (hdim : P + Q + 2 ≤ k)
    (p_num : Fin P → ℤ) (q_num : Fin Q → ℤ) (qlast_num : ℤ)
    (hbounds_range : (∀ i : Fin P, 0 ≤ p_num i) ∧
      (∀ j : Fin Q, 0 ≤ q_num j ∧ q_num j ≤ 50000) ∧ 0 ≤ qlast_num)
    (hp_bound : ∀ i : Fin P,
      (p_num i : ℝ) / 10000 ≤ H.adjEigenvalues ⟨1 + i.1, by rw [Fintype.card_fin]; omega⟩)
    (hq_bound : ∀ j : Fin Q,
      H.adjEigenvalues ⟨k - 1 - Q + j.1, by rw [Fintype.card_fin]; omega⟩ ≤
        -((q_num j : ℝ) / 10000))
    (hqlast_bound :
      H.adjEigenvalues ⟨k - 1, by rw [Fintype.card_fin]; omega⟩ ≤ -((qlast_num : ℝ) / 10000))
    (hmargin :
      let S : ℝ := (∑ i : Fin P, ((p_num i : ℝ) / 10000) ^ 2) +
        ∑ j : Fin Q, ((q_num j : ℝ) / 10000) ^ 2
      let C : ℝ := (∑ i : Fin P, ((p_num i : ℝ) / 10000) ^ 3) -
        ∑ j : Fin Q, ((q_num j : ℝ) / 10000) ^ 3
      let ql : ℝ := (qlast_num : ℝ) / 10000
      0 < S - 5 ∧ (S - 5) / 2 ≤ ql ^ 2 ∧
        ((S - 5) / 2) * (799 / 50) ≤ ql ^ 2 * (799 / 50) - ql ^ 3 ∧
        0 < (3 / 2 : ℝ) * (S - 5) * (799 / 50) + C - (S - 5) ^ 2 / (799 / 25) - 325 / 3196) :
    IsEmpty (H ↪g G) := by
  classical
  refine ⟨fun f ↦ ?_⟩
  let p : Fin P → ℝ := fun i ↦ (p_num i : ℝ) / 10000
  let q : Fin Q → ℝ := fun j ↦ (q_num j : ℝ) / 10000
  let q_last : ℝ := (qlast_num : ℝ) / 10000
  obtain ⟨hp_int, hq_int, hql_int⟩ := hbounds_range
  have hp_nonneg : ∀ i : Fin P, 0 ≤ p i := fun i ↦
    div_nonneg (by exact_mod_cast hp_int i) (by norm_num)
  have hq_nonneg : ∀ j : Fin Q, 0 ≤ q j := fun j ↦
    div_nonneg (by exact_mod_cast (hq_int j).1) (by norm_num)
  have hq_le : ∀ j : Fin Q, q j ≤ 5 := fun j ↦ by
    have hj : (q_num j : ℝ) ≤ 50000 := by exact_mod_cast (hq_int j).2
    dsimp only [q]; linarith
  have hqlast_nonneg : 0 ≤ q_last := div_nonneg (by exact_mod_cast hql_int) (by norm_num)
  have hcard : k ≤ Fintype.card V := by simpa using f.card_le
  set n := Fintype.card V
  have hn : P + Q + 2 ≤ n := hdim.trans hcard
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  set s := Real.sqrt ((m : ℝ) - 5 / 2)
  set ρ := G.adjSpectralRadius
  have hmR : (258 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hs0 : (799 / 50 : ℝ) ≤ s := sqrt_sub_five_halves_ge hm
  have hs_sq : s ^ 2 = (m : ℝ) - 5 / 2 := Real.sq_sqrt (by linarith)
  have hρ_pos : 0 < ρ := lt_of_le_of_lt (by linarith) hlo
  have hρ_sq : s ^ 2 < ρ ^ 2 := sq_lt_sq' (by linarith) hlo
  have hcard_edges : (G.edgeFinset.card : ℝ) = (m : ℝ) := by
    have heq : G.edgeFinset.card = m := by convert hm_eq using 2
    exact_mod_cast heq
  have hsum_sq : ∑ t : Fin n, G.adjEigenvalues t ^ 2 = 2 * (m : ℝ) := by
    rw [G.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset, hcard_edges]
  have hlam0 : G.adjEigenvalues ⟨0, Fintype.card_pos⟩ = ρ :=
    G.adjSpectralRadius_eq_adjEigenvalues_zero.symm
  have hpos_eig : ∀ i : Fin P, p i ≤ G.adjEigenvalues ⟨1 + i.1, by omega⟩ := fun i ↦ by
    have h := f.adjEigenvalues_le ⟨1 + i.1, by rw [Fintype.card_fin]; omega⟩
    have hidx : Fin.castLE f.card_le ⟨1 + i.1, by rw [Fintype.card_fin]; omega⟩ =
        ⟨1 + i.1, by omega⟩ := by
      ext; rfl
    rw [hidx] at h; exact (hp_bound i).trans h
  have hneg_eig : ∀ j : Fin Q, G.adjEigenvalues ⟨n - 1 - Q + j.1, by omega⟩ ≤ -q j := fun j ↦ by
    have h := f.le_adjEigenvalues (⟨k - 1 - Q + j.1, by rw [Fintype.card_fin]; omega⟩ :
      Fin (Fintype.card (Fin k)))
    have hidx : Fin.cast (Nat.add_sub_of_le f.card_le)
        ((⟨k - 1 - Q + j.1, by rw [Fintype.card_fin]; omega⟩ : Fin (Fintype.card (Fin k))).addNat
          (Fintype.card V - Fintype.card (Fin k))) = ⟨n - 1 - Q + j.1, by omega⟩ := by
      ext; simp only [Fin.val_cast, Fin.val_addNat, Fintype.card_fin]; omega
    rw [hidx] at h; exact h.trans (hq_bound j)
  have hlast_eig : G.adjEigenvalues ⟨n - 1, by omega⟩ ≤ -q_last := by
    have h := f.le_adjEigenvalues (⟨k - 1, by rw [Fintype.card_fin]; omega⟩ :
      Fin (Fintype.card (Fin k)))
    have hidx : Fin.cast (Nat.add_sub_of_le f.card_le)
        ((⟨k - 1, by rw [Fintype.card_fin]; omega⟩ : Fin (Fintype.card (Fin k))).addNat
          (Fintype.card V - Fintype.card (Fin k))) = ⟨n - 1, by omega⟩ := by
      ext; simp only [Fin.val_cast, Fin.val_addNat, Fintype.card_fin]; omega
    rw [hidx] at h; exact h.trans hqlast_bound
  have hpos_f : ∀ i : Fin P,
      p i ^ 2 * s + p i ^ 3 ≤ spectralCubic s (G.adjEigenvalues ⟨1 + i.1, by omega⟩) := fun i ↦ by
    have h := spectralCubic_mono_nonneg (s := s) (by linarith) (hp_nonneg i) (hpos_eig i)
    linarith [show spectralCubic s (p i) = p i ^ 2 * s + p i ^ 3 by
      simp only [spectralCubic_apply]; ring]
  have hneg_f : ∀ j : Fin Q,
      q j ^ 2 * s - q j ^ 3 ≤
        spectralCubic s (G.adjEigenvalues ⟨n - 1 - Q + j.1, by omega⟩) := fun j ↦ by
    set idx : Fin n := ⟨n - 1 - Q + j.1, by omega⟩
    have h3 := sum_three_elems_le (idx := idx) (by simp [idx]; omega)
      (by simp [idx]; have := j.2; omega) (fun t ↦ G.adjEigenvalues t ^ 2) (fun t ↦ sq_nonneg _)
    have h0eq : (⟨0, by omega⟩ : Fin n) = ⟨0, Fintype.card_pos⟩ := rfl
    rw [h0eq, hlam0, hsum_sq] at h3
    have hant : G.adjEigenvalues ⟨n - 1, by omega⟩ ≤ G.adjEigenvalues idx :=
      G.adjEigenvalues_antitone (Fin.le_def.mpr (by dsimp only [idx]; omega))
    have hneg_idx : G.adjEigenvalues idx ≤ 0 := (hneg_eig j).trans (by linarith [hq_nonneg j])
    exact spectralCubic_ge_of_nonlast_neg hs0 (hq_nonneg j) (hq_le j) (hneg_eig j) (by nlinarith)
  set S : ℝ := (∑ i : Fin P, p i ^ 2) + ∑ j : Fin Q, q j ^ 2
  set C : ℝ := (∑ i : Fin P, p i ^ 3) - ∑ j : Fin Q, q j ^ 3
  obtain ⟨hδ0, hql1, hql2, hmarg_pos⟩ := hmargin
  have hlast_sq : G.adjEigenvalues ⟨n - 1, by omega⟩ ^ 2 ≤ s ^ 2 - (S - 5) := by
    have h4 := sum_four_blocks_le hn (fun t ↦ G.adjEigenvalues t ^ 2) (fun t ↦ sq_nonneg _)
    have h0eq : (⟨0, by omega⟩ : Fin n) = ⟨0, Fintype.card_pos⟩ := rfl
    rw [h0eq, hlam0, hsum_sq] at h4
    have hp_sq : ∑ i : Fin P, p i ^ 2 ≤ ∑ i : Fin P, G.adjEigenvalues ⟨1 + i.1, by omega⟩ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ sq_le_sq' (by linarith [hp_nonneg i, hpos_eig i]) (hpos_eig i)
    have hq_sq : ∑ j : Fin Q, q j ^ 2 ≤
        ∑ j : Fin Q, G.adjEigenvalues ⟨n - 1 - Q + j.1, by omega⟩ ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ by have := hneg_eig j; have := hq_nonneg j; nlinarith
    have hS_def : S = (∑ i : Fin P, p i ^ 2) + ∑ j : Fin Q, q j ^ 2 := rfl
    nlinarith
  have hlast_f := spectralCubic_ge_of_last_neg hs0 hδ0 hqlast_nonneg hlast_eig hlast_sq hql1 hql2
  have hsum_pos_f : (∑ i : Fin P, p i ^ 2) * s + ∑ i : Fin P, p i ^ 3 ≤
      ∑ i : Fin P, spectralCubic s (G.adjEigenvalues ⟨1 + i.1, by omega⟩) := by
    simpa only [Finset.sum_add_distrib, Finset.sum_mul] using
      Finset.sum_le_sum (s := Finset.univ) fun (i : Fin P) _ ↦ hpos_f i
  have hsum_neg_f : (∑ j : Fin Q, q j ^ 2) * s - ∑ j : Fin Q, q j ^ 3 ≤
      ∑ j : Fin Q, spectralCubic s (G.adjEigenvalues ⟨n - 1 - Q + j.1, by omega⟩) := by
    simpa only [Finset.sum_sub_distrib, Finset.sum_mul] using
      Finset.sum_le_sum (s := Finset.univ) fun (j : Fin Q) _ ↦ hneg_f j
  have hcubic_le_ningZhai : ∀ t : Fin n, spectralCubic s (G.adjEigenvalues t) ≤
      (ρ + G.adjEigenvalues t) * G.adjEigenvalues t ^ 2 := fun t ↦ by
    simp only [spectralCubic_apply]; exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hblocks_le :
      (∑ i : Fin P, spectralCubic s (G.adjEigenvalues ⟨1 + i.1, by omega⟩)) +
        (∑ j : Fin Q, spectralCubic s (G.adjEigenvalues ⟨n - 1 - Q + j.1, by omega⟩)) +
        spectralCubic s (G.adjEigenvalues ⟨n - 1, by omega⟩) ≤
        ∑ t ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩,
          (ρ + G.adjEigenvalues t) * G.adjEigenvalues t ^ 2 := by
    have hsub := sum_three_blocks_le_erase_zero hn
      (fun t ↦ (ρ + G.adjEigenvalues t) * G.adjEigenvalues t ^ 2)
      fun t ↦ G.adjSpectralRadius_add_adjEigenvalues_mul_sq_nonneg t
    have hp_le := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin P) _ ↦
      hcubic_le_ningZhai ⟨1 + i.1, by omega⟩
    have hq_le' := Finset.sum_le_sum (s := Finset.univ) fun (j : Fin Q) _ ↦
      hcubic_le_ningZhai ⟨n - 1 - Q + j.1, by omega⟩
    have h0eq : (⟨0, by omega⟩ : Fin n) = ⟨0, Fintype.card_pos⟩ := rfl
    rw [h0eq] at hsub; linarith [hcubic_le_ningZhai ⟨n - 1, by omega⟩]
  have hNZ := hcf.sum_adjSpectralRadius_add_adjEigenvalues_mul_sq_eq
  rw [hcard_edges] at hNZ
  have hS_def : S = (∑ i : Fin P, p i ^ 2) + ∑ j : Fin Q, q j ^ 2 := rfl
  have hC_def : C = (∑ i : Fin P, p i ^ 3) - ∑ j : Fin Q, q j ^ 3 := rfl
  have hmono_s : (3 / 2 : ℝ) * (S - 5) * (799 / 50) ≤ (3 / 2 : ℝ) * (S - 5) * s :=
    mul_le_mul_of_nonneg_left hs0 (by linarith)
  linarith [show -5 * ρ < 2 * (ρ ^ 2 - (m : ℝ)) * ρ by nlinarith, five_mul_sqrt_sub_bound hm]

/-! ### Exclusion of $C_7$, $P_8$, and odd cycles $C_s$ (`7 ≤ s`) -/

/-- No triangle-free graph `G` of size `m ≥ 258` with `√(m - 5 / 2) < ρ(G) < √(m - 37 / 20)`
contains the 7-cycle $C_7$ as an induced subgraph. -/
theorem isEmpty_embedding_cycleGraph_seven {V : Type*} [Fintype V] {m : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hm_eq : G.edgeFinset.card = m) (hm : 258 ≤ m)
    (hlo : Real.sqrt ((m : ℝ) - 5 / 2) < G.adjSpectralRadius)
    (hhi : G.adjSpectralRadius < Real.sqrt ((m : ℝ) - 37 / 20)) :
    IsEmpty (SimpleGraph.cycleGraph 7 ↪g G) := by
  apply isEmpty_embedding_of_certified_eigenvalues hcf hm_eq hm hlo hhi (SimpleGraph.cycleGraph 7)
    (by decide) ![12467, 12467] ![4448, 4448, 18017] 18017 (by decide)
  · intro i; fin_cases i
    · exact certify_pos_eigenvalue _ 12467 (Matrix.of ![![378, 69], ![378, 457], ![378, 501],
        ![378, 168], ![378, -292], ![378, -532], ![378, -371]]) (by decide)
    · exact certify_pos_eigenvalue _ 12467 (Matrix.of ![![1134, 207, 1590], ![1134, 1372, 829],
        ![1134, 1504, -556], ![1134, 503, -1523], ![1134, -877, -1343], ![1134, -1596, -152],
        ![1134, -1114, 1153]]) (by decide)
  · intro j; fin_cases j
    · exact certify_neg_eigenvalue _ 4448 (Matrix.of ![![10, -5345, 16, 5345],
        ![-5213, 1180, 2305, -4823], ![2310, 4820, -4169, 3345], ![4185, -3325, 5208, -1205],
        ![-4173, -3341, -5215, -1174], ![-2328, 4812, 4189, 3320],
        ![5209, 1199, -2334, -4809]]) (by decide)
    · exact certify_neg_eigenvalue _ 4448 (Matrix.of ![![-5345, 16, 5345], ![1180, 2305, -4823],
        ![4820, -4169, 3345], ![-3325, 5208, -1205], ![-3341, -5215, -1174], ![4812, 4189, 3320],
        ![1199, -2334, -4809]]) (by decide)
    · exact certify_neg_eigenvalue _ 18017 (Matrix.of ![![0, 53], ![23, -48], ![-42, 33],
        ![52, -12], ![-52, -12], ![42, 33], ![-23, -48]]) (by decide)
  · exact certify_neg_eigenvalue _ 18017
      (Matrix.of ![![53], ![-48], ![33], ![-12], ![-12], ![33], ![-48]]) (by decide)
  · norm_num [Fin.sum_univ_two, Fin.sum_univ_three]

/-- No triangle-free graph `G` of size `m ≥ 258` with `√(m - 5 / 2) < ρ(G) < √(m - 37 / 20)`
contains the 8-vertex path $P_8$ as an induced subgraph. -/
theorem isEmpty_embedding_pathGraph_eight {V : Type*} [Fintype V] {m : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hm_eq : G.edgeFinset.card = m) (hm : 258 ≤ m)
    (hlo : Real.sqrt ((m : ℝ) - 5 / 2) < G.adjSpectralRadius)
    (hhi : G.adjSpectralRadius < Real.sqrt ((m : ℝ) - 37 / 20)) :
    IsEmpty (SimpleGraph.pathGraph 8 ↪g G) := by
  apply isEmpty_embedding_of_certified_eigenvalues hcf hm_eq hm hlo hhi (SimpleGraph.pathGraph 8)
    (by decide) ![15318, 9997, 3470] ![3470, 9997, 15318] 18791 (by decide)
  · intro i; fin_cases i
    · exact certify_pos_eigenvalue _ 15318 (Matrix.of ![![8, 15], ![15, 23], ![20, 20], ![23, 8],
        ![23, -8], ![20, -20], ![15, -23], ![8, -15]]) (by decide)
    · exact certify_pos_eigenvalue _ 9997 (Matrix.of ![![8, 15, -20], ![15, 23, -20],
        ![20, 20, 0], ![23, 8, 20], ![23, -8, 20], ![20, -20, 0], ![15, -23, -20],
        ![8, -15, -20]]) (by decide)
    · exact certify_pos_eigenvalue _ 3470 (Matrix.of ![![161, 303, -408, -464],
        ![303, 464, -408, -161], ![408, 408, 0, 408], ![464, 161, 408, 303],
        ![464, -161, 408, -303], ![408, -408, 0, -408], ![303, -464, -408, 161],
        ![161, -303, -408, 464]]) (by decide)
  · intro j; fin_cases j
    · exact certify_neg_eigenvalue _ 3470 (Matrix.of ![![-464, 408, -303, 161],
        ![161, -408, 464, -303], ![408, 0, -408, 408], ![-303, 408, 161, -464],
        ![-303, -408, 161, 464], ![408, 0, -408, -408], ![161, 408, 464, 303],
        ![-464, -408, -303, -161]]) (by decide)
    · exact certify_neg_eigenvalue _ 9997 (Matrix.of ![![20, -15, 8], ![-20, 23, -15],
        ![0, -20, 20], ![20, 8, -23], ![-20, 8, 23], ![0, -20, -20], ![20, 23, 15],
        ![-20, -15, -8]]) (by decide)
    · exact certify_neg_eigenvalue _ 15318 (Matrix.of ![![-15, 8], ![23, -15], ![-20, 20],
        ![8, -23], ![8, 23], ![-20, -20], ![23, 15], ![-15, -8]]) (by decide)
  · exact certify_neg_eigenvalue _ 18791
      (Matrix.of ![![8], ![-15], ![20], ![-23], ![23], ![-20], ![15], ![-8]]) (by decide)
  · norm_num [Fin.sum_univ_three]

/-- Every cycle $C_s$ of length `9 ≤ s` contains $P_8$ as an induced subgraph. -/
def pathGraphEightEmbeddingCycleGraph {s : ℕ} (hs : 9 ≤ s) :
    SimpleGraph.pathGraph 8 ↪g SimpleGraph.cycleGraph s where
  toFun := Fin.castLE (by omega)
  inj' := Fin.castLE_injective (by omega)
  map_rel_iff' := by
    intro a b
    rw [SimpleGraph.cycleGraph_adj', SimpleGraph.pathGraph_adj]
    dsimp only [RelEmbedding.coe_mk, Function.Embedding.coeFn_mk]
    have hsub : ∀ x y : Fin 8, ((Fin.castLE (by omega) x - Fin.castLE (by omega) y : Fin s).val =
        1 ↔ y.1 + 1 = x.1) := fun x y ↦ by
      have hx : x.1 < 8 := x.2; have hy : y.1 < 8 := y.2
      rw [Fin.sub_def]; simp only [Fin.val_castLE]
      rcases le_or_gt y.1 x.1 with hle | hgt
      · rw [show s - y.1 + x.1 = s + (x.1 - y.1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [hsub a b, hsub b a, or_comm]

/-- For every odd integer `s ≥ 7`, no triangle-free graph `G` of size `m ≥ 258` with
`√(m - 5 / 2) < ρ(G) < √(m - 37 / 20)` contains the odd cycle $C_s$ as an induced subgraph. -/
theorem isEmpty_embedding_cycleGraph_of_odd_ge_seven {V : Type*} [Fintype V] {m s : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (hs_odd : Odd s) (hs_ge : 7 ≤ s)
    (hcf : G.CliqueFree 3) (hm_eq : G.edgeFinset.card = m) (hm : 258 ≤ m)
    (hlo : Real.sqrt ((m : ℝ) - 5 / 2) < G.adjSpectralRadius)
    (hhi : G.adjSpectralRadius < Real.sqrt ((m : ℝ) - 37 / 20)) :
    IsEmpty (SimpleGraph.cycleGraph s ↪g G) := by
  obtain ⟨k, rfl⟩ := hs_odd
  rcases eq_or_lt_of_le hs_ge with heq | hlt
  · obtain rfl : k = 3 := by omega
    exact isEmpty_embedding_cycleGraph_seven hcf hm_eq hm hlo hhi
  · refine ⟨fun f ↦ (isEmpty_embedding_pathGraph_eight hcf hm_eq hm hlo hhi).false
      ((pathGraphEightEmbeddingCycleGraph (by omega)).trans f)⟩

/-! ### Exclusion of $H_1, H_2, H_3$ -/

/-- No triangle-free graph `G` of size `m ≥ 258` with `√(m - 5 / 2) < ρ(G) < √(m - 37 / 20)`
contains $H_1$ as an induced subgraph. -/
theorem isEmpty_embedding_graphH1 {V : Type*} [Fintype V] {m : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hm_eq : G.edgeFinset.card = m) (hm : 258 ≤ m)
    (hlo : Real.sqrt ((m : ℝ) - 5 / 2) < G.adjSpectralRadius)
    (hhi : G.adjSpectralRadius < Real.sqrt ((m : ℝ) - 37 / 20)) :
    IsEmpty (graphH1 ↪g G) := by
  apply isEmpty_embedding_of_certified_eigenvalues hcf hm_eq hm hlo hhi graphH1
    (by decide) ![13736, 6178] ![4510, 16178] 25013 (by decide)
  · intro i; fin_cases i
    · exact certify_pos_eigenvalue _ 13736 (Matrix.of ![![-1960, -840], ![-1008, 646],
        ![-638, 1727], ![-638, 1727], ![-1008, 646], ![-760, -611], ![-760, -611], ![-760, -611],
        ![-760, -611]]) (by decide)
    · exact certify_pos_eigenvalue _ 6178 (Matrix.of ![![-65, -28, 0], ![-34, 22, 60],
        ![-21, 58, 37], ![-21, 58, -37], ![-34, 22, -60], ![-25, -20, 0], ![-25, -20, 0],
        ![-25, -20, 0], ![-25, -20, 0]]) (by decide)
  · intro j; fin_cases j
    · exact certify_neg_eigenvalue _ 4510 (Matrix.of ![![-117, 0, 693], ![-493, 372, -313],
        ![340, -602, 89], ![340, 602, 89], ![-493, -372, -313], ![260, 0, -277], ![260, 0, -277],
        ![260, 0, -277], ![260, 0, -277]]) (by decide)
    · exact certify_neg_eigenvalue _ 16178 (Matrix.of ![![0, 69], ![37, -31], ![-60, 9], ![60, 9],
        ![-37, -31], ![0, -28], ![0, -28], ![0, -28], ![0, -28]]) (by decide)
  · exact certify_neg_eigenvalue _ 25013
      (Matrix.of ![![69], ![-31], ![9], ![9], ![-31], ![-28], ![-28], ![-28], ![-28]]) (by decide)
  · norm_num [Fin.sum_univ_two]

/-- No triangle-free graph `G` of size `m ≥ 258` with `√(m - 5 / 2) < ρ(G) < √(m - 37 / 20)`
contains $H_2$ as an induced subgraph. -/
theorem isEmpty_embedding_graphH2 {V : Type*} [Fintype V] {m : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hm_eq : G.edgeFinset.card = m) (hm : 258 ≤ m)
    (hlo : Real.sqrt ((m : ℝ) - 5 / 2) < G.adjSpectralRadius)
    (hhi : G.adjSpectralRadius < Real.sqrt ((m : ℝ) - 37 / 20)) :
    IsEmpty (graphH2 ↪g G) := by
  apply isEmpty_embedding_of_certified_eigenvalues hcf hm_eq hm hlo hhi graphH2
    (by decide) ![9998, 7235, 4140] ![5890, 17755] 24140 (by decide)
  · intro i; fin_cases i
    · exact certify_pos_eigenvalue _ 9998 (Matrix.of ![![-20, -25], ![-22, 0], ![-22, 0],
        ![-20, 25], ![-15, 0], ![-16, -25], ![-16, 25]]) (by decide)
    · exact certify_pos_eigenvalue _ 7235 (Matrix.of ![![-1204, -1500, -788], ![-1314, 0, 1132],
        ![-1314, 0, 1132], ![-1204, 1500, -788], ![-911, 0, -2178], ![-953, -1500, 475],
        ![-953, 1500, 475]]) (by decide)
    · exact certify_pos_eigenvalue _ 4140 (Matrix.of ![![-40, -50, -26, 35], ![-44, 0, 38, 50],
        ![-44, 0, 38, -50], ![-40, 50, -26, -35], ![-30, 0, -73, 0], ![-32, -50, 16, -35],
        ![-32, 50, 16, 35]]) (by decide)
  · intro j; fin_cases j
    · exact certify_neg_eigenvalue _ 5890 (Matrix.of ![![61, 516, 354], ![-394, -102, -500],
        ![-394, -102, 500], ![61, 516, -354], ![-207, -581, 0], ![565, -233, -354],
        ![565, -233, 354]]) (by decide)
    · exact certify_neg_eigenvalue _ 17755 (Matrix.of ![![26, 18], ![-5, -25], ![-5, 25],
        ![26, -18], ![-29, 0], ![-12, -18], ![-12, 18]]) (by decide)
  · exact certify_neg_eigenvalue _ 24140
      (Matrix.of ![![35], ![-50], ![50], ![-35], ![0], ![-35], ![35]]) (by decide)
  · norm_num [Fin.sum_univ_three, Fin.sum_univ_two]

/-- No triangle-free graph `G` of size `m ≥ 258` with `√(m - 5 / 2) < ρ(G) < √(m - 37 / 20)`
contains $H_3$ as an induced subgraph. -/
theorem isEmpty_embedding_graphH3 {V : Type*} [Fintype V] {m : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hm_eq : G.edgeFinset.card = m) (hm : 258 ≤ m)
    (hlo : Real.sqrt ((m : ℝ) - 5 / 2) < G.adjSpectralRadius)
    (hhi : G.adjSpectralRadius < Real.sqrt ((m : ℝ) - 37 / 20)) :
    IsEmpty (graphH3 ↪g G) := by
  apply isEmpty_embedding_of_certified_eigenvalues hcf hm_eq hm hlo hhi graphH3
    (by decide) ![9998, 6418] ![19997] 23232 (by decide)
  · intro i; fin_cases i
    · exact certify_pos_eigenvalue _ 9998 (Matrix.of ![![-20, 20], ![-17, 20], ![-25, 0],
        ![-17, -20], ![-20, -20], ![-17, 20], ![-17, -20]]) (by decide)
    · exact certify_pos_eigenvalue _ 6418 (Matrix.of ![![-3953, 4082, 5446], ![-3323, 4082, -975],
        ![-4957, 0, -6072], ![-3323, -4082, -975], ![-3953, -4082, 5446], ![-3323, 4082, -975],
        ![-3323, -4082, -975]]) (by decide)
  · intro j; fin_cases j
    exact certify_neg_eigenvalue _ 19997 (Matrix.of ![![58, 22], ![-29, -36], ![0, 62],
      ![29, -36], ![-58, 22], ![-29, -36], ![29, -36]]) (by decide)
  · exact certify_neg_eigenvalue _ 23232
      (Matrix.of ![![11], ![-18], ![31], ![-18], ![11], ![-18], ![-18]]) (by decide)
  · norm_num [Fin.sum_univ_two, Fin.sum_univ_one]

/-- Combined exclusion of $\{H_1, H_2, H_3\}$ for triangle-free graphs in the spectral window
`√(m - 5 / 2) < ρ(G) < √(m - 37 / 20)` (`258 ≤ m`). -/
theorem isEmpty_embedding_graphH123 {V : Type*} [Fintype V] {m : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hm_eq : G.edgeFinset.card = m) (hm : 258 ≤ m)
    (hlo : Real.sqrt ((m : ℝ) - 5 / 2) < G.adjSpectralRadius)
    (hhi : G.adjSpectralRadius < Real.sqrt ((m : ℝ) - 37 / 20)) :
    IsEmpty (graphH1 ↪g G) ∧ IsEmpty (graphH2 ↪g G) ∧ IsEmpty (graphH3 ↪g G) :=
  ⟨isEmpty_embedding_graphH1 hcf hm_eq hm hlo hhi,
    isEmpty_embedding_graphH2 hcf hm_eq hm hlo hhi,
    isEmpty_embedding_graphH3 hcf hm_eq hm hlo hhi⟩

/-! ### Isomorphism $T_3 \cong H_2$ and exclusion of $T_1, T_2, T_3, T_4$ -/

/-- Graph isomorphism between $T_3$ and $H_2$ given by transposing vertices `1` and `5`. -/
def graphT3IsoGraphH2 : graphT3 ≃g graphH2 where
  toEquiv := Equiv.swap (1 : Fin 7) (5 : Fin 7)
  map_rel_iff' := by decide

/-- No triangle-free graph `G` of size `m ≥ 258` with `√(m - 5 / 2) < ρ(G) < √(m - 37 / 20)`
contains $T_1$ as an induced subgraph. -/
theorem isEmpty_embedding_graphT1 {V : Type*} [Fintype V] {m : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hm_eq : G.edgeFinset.card = m) (hm : 258 ≤ m)
    (hlo : Real.sqrt ((m : ℝ) - 5 / 2) < G.adjSpectralRadius)
    (hhi : G.adjSpectralRadius < Real.sqrt ((m : ℝ) - 37 / 20)) :
    IsEmpty (graphT1 ↪g G) := by
  apply isEmpty_embedding_of_certified_eigenvalues hcf hm_eq hm hlo hhi graphT1
    (by decide) ![12736, 8017] ![5547, 16508] 22467 (by decide)
  · intro i; fin_cases i
    · exact certify_pos_eigenvalue _ 12736 (Matrix.of ![![-1463, -336], ![-1463, -336],
        ![-953, 1136], ![-802, 1783], ![-953, 1136], ![-1063, -1228],
        ![-1063, -1228]]) (by decide)
    · exact certify_pos_eigenvalue _ 8017 (Matrix.of ![![-24, -6, 21], ![-24, -6, -21],
        ![-16, 19, -26], ![-13, 30, 0], ![-16, 19, 26], ![-18, -20, 12],
        ![-18, -20, -12]]) (by decide)
  · intro j; fin_cases j
    · exact certify_neg_eigenvalue _ 5547 (Matrix.of ![![-23, 22, 52], ![23, 22, -52],
        ![-42, -51, 23], ![0, 61, 0], ![42, -51, -23], ![-52, -8, -42],
        ![52, -8, 42]]) (by decide)
    · exact certify_neg_eigenvalue _ 16508 (Matrix.of ![![22, 52], ![22, -52], ![-51, 23],
        ![61, 0], ![-51, -23], ![-8, -42], ![-8, 42]]) (by decide)
  · exact certify_neg_eigenvalue _ 22467
      (Matrix.of ![![52], ![-52], ![23], ![0], ![-23], ![-42], ![42]]) (by decide)
  · norm_num [Fin.sum_univ_two]

/-- No triangle-free graph `G` of size `m ≥ 258` with `√(m - 5 / 2) < ρ(G) < √(m - 37 / 20)`
contains $T_2$ as an induced subgraph. -/
theorem isEmpty_embedding_graphT2 {V : Type*} [Fintype V] {m : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hm_eq : G.edgeFinset.card = m) (hm : 258 ≤ m)
    (hlo : Real.sqrt ((m : ℝ) - 5 / 2) < G.adjSpectralRadius)
    (hhi : G.adjSpectralRadius < Real.sqrt ((m : ℝ) - 37 / 20)) :
    IsEmpty (graphT2 ↪g G) := by
  apply isEmpty_embedding_of_certified_eigenvalues hcf hm_eq hm hlo hhi graphT2
    (by decide) ![9998, 9998, 4704] ![9998, 18134] 19998 (by decide)
  · intro i; fin_cases i
    · exact certify_pos_eigenvalue _ 9998 (Matrix.of ![![45, -58], ![38, 0], ![45, 58], ![33, 29],
        ![33, -29], ![33, -29], ![33, 29]]) (by decide)
    · exact certify_pos_eigenvalue _ 9998 (Matrix.of ![![45, -58, 0], ![38, 0, 0], ![45, 58, 0],
        ![33, 29, -50], ![33, -29, -50], ![33, -29, 50], ![33, 29, 50]]) (by decide)
    · exact certify_pos_eigenvalue _ 4704 (Matrix.of ![![4496, -5774, 0, -1707],
        ![3838, 0, 0, -7252], ![4496, 5774, 0, -1707], ![3348, 2887, -5000, 3224],
        ![3348, -2887, -5000, 3224], ![3348, -2887, 5000, 3224],
        ![3348, 2887, 5000, 3224]]) (by decide)
  · intro j; fin_cases j
    · exact certify_neg_eigenvalue _ 9998 (Matrix.of ![![0, 26, -20], ![0, -29, 0], ![0, 26, 20],
        ![-25, -9, -20], ![25, -9, 20], ![-25, -9, 20], ![25, -9, -20]]) (by decide)
    · exact certify_neg_eigenvalue _ 18134 (Matrix.of ![![156, -122], ![-171, 0], ![156, 122],
        ![-55, -122], ![-55, 122], ![-55, 122], ![-55, -122]]) (by decide)
  · exact certify_neg_eigenvalue _ 19998
      (Matrix.of ![![-20], ![0], ![20], ![-20], ![20], ![20], ![-20]]) (by decide)
  · norm_num [Fin.sum_univ_three, Fin.sum_univ_two]

/-- No triangle-free graph `G` of size `m ≥ 258` with `√(m - 5 / 2) < ρ(G) < √(m - 37 / 20)`
contains $T_3$ as an induced subgraph. -/
theorem isEmpty_embedding_graphT3 {V : Type*} [Fintype V] {m : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hm_eq : G.edgeFinset.card = m) (hm : 258 ≤ m)
    (hlo : Real.sqrt ((m : ℝ) - 5 / 2) < G.adjSpectralRadius)
    (hhi : G.adjSpectralRadius < Real.sqrt ((m : ℝ) - 37 / 20)) :
    IsEmpty (graphT3 ↪g G) :=
  ⟨fun f ↦ (isEmpty_embedding_graphH2 hcf hm_eq hm hlo hhi).false
    (graphT3IsoGraphH2.symm.toEmbedding.trans f)⟩

/-- No triangle-free graph `G` of size `m ≥ 258` with `√(m - 5 / 2) < ρ(G) < √(m - 37 / 20)`
contains $T_4$ as an induced subgraph. -/
theorem isEmpty_embedding_graphT4 {V : Type*} [Fintype V] {m : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hm_eq : G.edgeFinset.card = m) (hm : 258 ≤ m)
    (hlo : Real.sqrt ((m : ℝ) - 5 / 2) < G.adjSpectralRadius)
    (hhi : G.adjSpectralRadius < Real.sqrt ((m : ℝ) - 37 / 20)) :
    IsEmpty (graphT4 ↪g G) := by
  apply isEmpty_embedding_of_certified_eigenvalues hcf hm_eq hm hlo hhi graphT4
    (by decide) ![11759, 6559] ![2644, 18321] 21830 (by decide)
  · intro i; fin_cases i
    · exact certify_pos_eigenvalue _ 11759 (Matrix.of ![![-1337, -1050], ![-1119, -944],
        ![-1403, -60], ![-1195, 1817], ![-1035, 652], ![-1119, -944], ![-488, 1545]]) (by decide)
    · exact certify_pos_eigenvalue _ 6559 (Matrix.of ![![-1337, -1050, 1407],
        ![-1119, -944, -475], ![-1403, -60, -1719], ![-1195, 1817, -178], ![-1035, 652, 1873],
        ![-1119, -944, -475], ![-488, 1545, -271]]) (by decide)
  · intro j; fin_cases j
    · exact certify_neg_eigenvalue _ 2644 (Matrix.of ![![-2989, 3968, -4604],
        ![-1452, -903, 4556], ![3373, -2313, -5342], ![2011, 6044, 2552], ![3695, -5464, 940],
        ![-1452, -903, 4556], ![-7601, -3299, -1169]]) (by decide)
    · exact certify_neg_eigenvalue _ 18321 (Matrix.of ![![119, -138], ![-27, 137], ![-69, -160],
        ![181, 77], ![-164, 28], ![-27, 137], ![-99, -35]]) (by decide)
  · exact certify_neg_eigenvalue _ 21830
      (Matrix.of ![![-23], ![23], ![-27], ![13], ![5], ![23], ![-6]]) (by decide)
  · norm_num [Fin.sum_univ_two]

/-- Combined exclusion of $\{T_1, T_2, T_3, T_4\}$ for triangle-free graphs in the spectral window
`√(m - 5 / 2) < ρ(G) < √(m - 37 / 20)` (`258 ≤ m`). -/
theorem isEmpty_embedding_graphT1234 {V : Type*} [Fintype V] {m : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (hm_eq : G.edgeFinset.card = m) (hm : 258 ≤ m)
    (hlo : Real.sqrt ((m : ℝ) - 5 / 2) < G.adjSpectralRadius)
    (hhi : G.adjSpectralRadius < Real.sqrt ((m : ℝ) - 37 / 20)) :
    IsEmpty (graphT1 ↪g G) ∧ IsEmpty (graphT2 ↪g G) ∧
      IsEmpty (graphT3 ↪g G) ∧ IsEmpty (graphT4 ↪g G) :=
  ⟨isEmpty_embedding_graphT1 hcf hm_eq hm hlo hhi,
    isEmpty_embedding_graphT2 hcf hm_eq hm hlo hhi,
    isEmpty_embedding_graphT3 hcf hm_eq hm hlo hhi,
    isEmpty_embedding_graphT4 hcf hm_eq hm hlo hhi⟩

end Papers.arxiv_2304_00716
