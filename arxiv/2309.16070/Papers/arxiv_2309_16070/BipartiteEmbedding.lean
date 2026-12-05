module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gavin Robertson, "Negative type and
   bi-lipschitz embeddings into Hilbert space", arXiv:2309.16070,
   https://arxiv.org/abs/2309.16070. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2309_16070.DistortedNegativeType

/-!
# Contraction, Expansion, and Optimal Embeddings of $K_{m,n}$

This module formalizes Section 4 (Definition 4.1 and Subsection 4.1) of Gavin Robertson,
*Negative type and bi-lipschitz embeddings into Hilbert space* (`arXiv:2309.16070`), together with
a self-contained counterexample showing why the unadjusted max-ratio formula in the literal text of
Theorem 1.6 and Corollary 2.5 requires $\max\{1, \cdot\}$ on two-point metric spaces.

## Main Definitions & Results

- `contraction`, `expansion`, `semimetricDistortion_eq_contraction_mul_expansion`: Definition 4.1
  and the multiplicative distortion identity
  $\mathrm{dist}(f) = \mathrm{cont}(f)\,\mathrm{expan}(f)$.
- `completeGraphDist`, `standardSimplexEmbedding`, `dist_standardSimplexEmbedding`,
  `norm_sq_standardSimplexEmbedding`: the standard regular simplex isometric embedding of $K_r$
  into $\mathbb{R}^{r-1}$.
- `KmnVertex`, `kmnDist`, `kmnDist_isSemimetric`: the bipartite graph $K_{m,n}$ with its graph
  metric.
- `kmnWitnessVec`, `kmnWitnessMatrix`, `kmnWitnessMatrix_isCenteredPosSemidef`: Lemma 4.2.
- `kmnSupremalExponent`, `kmnEmbedding`, `kmn_optimal_embedding`: Theorem 4.3, determining the
  supremal negative type $\wp_{K_{m,n}}$, the optimal Euclidean embedding for $p \ge \wp_{K_{m,n}}$,
  and the exact Euclidean distortion $c_2(K_{m,n}, d^{p/2})$ for all $p \ge 0$.
- `kmn_hasDistortedPNegativeType_iff`, `kmn_hasStrictDistortedPNegativeType_iff`: Corollaries 4.4
  and 4.5.
- `theorem_1_6_counterexample`: explicit verification on $(\mathrm{Fin}\, 2, \mathrm{dist})$ that
  $c_2(\mathrm{Fin}\, 2, \mathrm{dist})^2 = 1$ while every nonzero $Q \in \mathcal{O}_2(\mathbb{R})$
  has Linial–London–Rabinovich ratio $0$.
-/

public section

universe u

namespace Papers.arxiv_2309_16070

open scoped InnerProductSpace RealInnerProductSpace ENNReal Matrix

section ContractionExpansion

/-- **Definition 4.1(1) (`Expansion Contraction Definition`, `main.tex:368-370`).** The
*contraction* of a map $f : (X, d_X) \to (Y, d_Y)$ is
$\mathrm{cont}(f) = \sup_{x \neq y} \frac{d_X(x, y)}{d_Y(f(x), f(y))}$. -/
noncomputable def contraction {X Y : Type*} (dX : X → X → ℝ) (dY : Y → Y → ℝ) (f : X → Y) : ℝ :=
  sSup {r : ℝ | ∃ x y : X, x ≠ y ∧ r = dX x y / dY (f x) (f y)}

/-- **Definition 4.1(2) (`Expansion Contraction Definition`, `main.tex:371-373`).** The
*expansion* of a map $f : (X, d_X) \to (Y, d_Y)$ is
$\mathrm{expan}(f) = \sup_{x \neq y} \frac{d_Y(f(x), f(y))}{d_X(x, y)}$. -/
noncomputable def expansion {X Y : Type*} (dX : X → X → ℝ) (dY : Y → Y → ℝ) (f : X → Y) : ℝ :=
  sSup {r : ℝ | ∃ x y : X, x ≠ y ∧ r = dY (f x) (f y) / dX x y}

private lemma contractionSet_bddAbove {X Y : Type*} (hfin : Finite X)
    (dX : X → X → ℝ) (dY : Y → Y → ℝ) (f : X → Y) :
    BddAbove {r : ℝ | ∃ x y : X, x ≠ y ∧ r = dX x y / dY (f x) (f y)} := by
  let _ : Fintype X := Fintype.ofFinite X
  refine ⟨∑ p : X × X, |dX p.1 p.2 / dY (f p.1) (f p.2)|, ?_⟩
  rintro r ⟨x, y, _, rfl⟩
  exact (le_abs_self _).trans
    (Finset.single_le_sum (f := fun p : X × X ↦ |dX p.1 p.2 / dY (f p.1) (f p.2)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (x, y)))

private lemma expansionSet_bddAbove {X Y : Type*} (hfin : Finite X)
    (dX : X → X → ℝ) (dY : Y → Y → ℝ) (f : X → Y) :
    BddAbove {r : ℝ | ∃ x y : X, x ≠ y ∧ r = dY (f x) (f y) / dX x y} := by
  let _ : Fintype X := Fintype.ofFinite X
  refine ⟨∑ p : X × X, |dY (f p.1) (f p.2) / dX p.1 p.2|, ?_⟩
  rintro r ⟨x, y, _, rfl⟩
  exact (le_abs_self _).trans
    (Finset.single_le_sum (f := fun p : X × X ↦ |dY (f p.1) (f p.2) / dX p.1 p.2|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (x, y)))

private lemma le_contraction_of_ne {X Y : Type*} (hfin : Finite X)
    (dX : X → X → ℝ) (dY : Y → Y → ℝ) (f : X → Y) {x y : X} (hxy : x ≠ y) :
    dX x y / dY (f x) (f y) ≤ contraction dX dY f :=
  le_csSup (contractionSet_bddAbove hfin dX dY f) ⟨x, y, hxy, rfl⟩

private lemma le_expansion_of_ne {X Y : Type*} (hfin : Finite X)
    (dX : X → X → ℝ) (dY : Y → Y → ℝ) (f : X → Y) {x y : X} (hxy : x ≠ y) :
    dY (f x) (f y) / dX x y ≤ expansion dX dY f :=
  le_csSup (expansionSet_bddAbove hfin dX dY f) ⟨x, y, hxy, rfl⟩

private lemma contraction_le_of_forall {X Y : Type*} [Fintype X] (hcard : 2 ≤ Fintype.card X)
    {dX : X → X → ℝ} {dY : Y → Y → ℝ} {f : X → Y} {B : ℝ}
    (hB : ∀ x y : X, x ≠ y → dX x y / dY (f x) (f y) ≤ B) :
    contraction dX dY f ≤ B := by
  obtain ⟨x₀, y₀, hne⟩ := Fintype.one_lt_card_iff.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hcard)
  refine csSup_le ⟨dX x₀ y₀ / dY (f x₀) (f y₀), ⟨x₀, y₀, hne, rfl⟩⟩ ?_
  rintro r ⟨x, y, hxy, rfl⟩
  exact hB x y hxy

private lemma expansion_le_of_forall {X Y : Type*} [Fintype X] (hcard : 2 ≤ Fintype.card X)
    {dX : X → X → ℝ} {dY : Y → Y → ℝ} {f : X → Y} {B : ℝ}
    (hB : ∀ x y : X, x ≠ y → dY (f x) (f y) / dX x y ≤ B) :
    expansion dX dY f ≤ B := by
  obtain ⟨x₀, y₀, hne⟩ := Fintype.one_lt_card_iff.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hcard)
  refine csSup_le ⟨dY (f x₀) (f y₀) / dX x₀ y₀, ⟨x₀, y₀, hne, rfl⟩⟩ ?_
  rintro r ⟨x, y, hxy, rfl⟩
  exact hB x y hxy

private lemma contraction_pos {X Y : Type*} [Fintype X] (hcard : 2 ≤ Fintype.card X)
    {dX : X → X → ℝ} (hdX : Metric.IsSemimetric dX)
    {dY : Y → Y → ℝ} (hdY : Metric.IsSemimetric dY)
    {f : X → Y} (hf : Function.Injective f) :
    0 < contraction dX dY f := by
  obtain ⟨x₀, y₀, hne⟩ := Fintype.one_lt_card_iff.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hcard)
  have hdx : 0 < dX x₀ y₀ := hdX.pos_of_ne hne
  have hdy : 0 < dY (f x₀) (f y₀) := hdY.pos_of_ne (fun h ↦ hne (hf h))
  exact (div_pos hdx hdy).trans_le (le_contraction_of_ne (Finite.of_fintype X) dX dY f hne)

private lemma expansion_pos {X Y : Type*} [Fintype X] (hcard : 2 ≤ Fintype.card X)
    {dX : X → X → ℝ} (hdX : Metric.IsSemimetric dX)
    {dY : Y → Y → ℝ} (hdY : Metric.IsSemimetric dY)
    {f : X → Y} (hf : Function.Injective f) :
    0 < expansion dX dY f := by
  obtain ⟨x₀, y₀, hne⟩ := Fintype.one_lt_card_iff.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hcard)
  have hdx : 0 < dX x₀ y₀ := hdX.pos_of_ne hne
  have hdy : 0 < dY (f x₀) (f y₀) := hdY.pos_of_ne (fun h ↦ hne (hf h))
  exact (div_pos hdy hdx).trans_le (le_expansion_of_ne (Finite.of_fintype X) dX dY f hne)

private lemma hasSemimetricDistortion_contraction_mul_expansion {X Y : Type*} [Fintype X]
    (hcard : 2 ≤ Fintype.card X) {dX : X → X → ℝ} (hdX : Metric.IsSemimetric dX)
    {dY : Y → Y → ℝ} (hdY : Metric.IsSemimetric dY)
    {f : X → Y} (hf : Function.Injective f) :
    Metric.HasSemimetricDistortion dX dY (contraction dX dY f * expansion dX dY f) f := by
  have hK : 0 < contraction dX dY f := contraction_pos hcard hdX hdY hf
  refine Metric.hasSemimetricDistortion_iff.mpr ⟨(contraction dX dY f)⁻¹, inv_pos.mpr hK, ?_⟩
  intro x y
  by_cases hxy : x = y
  · subst hxy
    simp [hdX.self, hdY.self]
  · have hdx : 0 < dX x y := hdX.pos_of_ne hxy
    have hdy : 0 < dY (f x) (f y) := hdY.pos_of_ne (fun h ↦ hxy (hf h))
    have h1 := le_contraction_of_ne (Finite.of_fintype X) dX dY f hxy
    have h2 := le_expansion_of_ne (Finite.of_fintype X) dX dY f hxy
    refine ⟨?_, ?_⟩
    · have hmul : dX x y ≤ contraction dX dY f * dY (f x) (f y) := (div_le_iff₀ hdy).mp h1
      calc (contraction dX dY f)⁻¹ * dX x y
          ≤ (contraction dX dY f)⁻¹ * (contraction dX dY f * dY (f x) (f y)) :=
            mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hK.le)
        _ = dY (f x) (f y) := by field_simp [hK.ne']
    · have hmul : dY (f x) (f y) ≤ expansion dX dY f * dX x y := (div_le_iff₀ hdx).mp h2
      calc dY (f x) (f y)
          ≤ expansion dX dY f * dX x y := hmul
        _ = (contraction dX dY f)⁻¹ * (contraction dX dY f * expansion dX dY f) * dX x y := by
            field_simp [hK.ne']

/-- **Definition 4.1 (`main.tex:377-379`).** For an injective map $f : (X, d_X) \to (Y, d_Y)$
between finite semimetric spaces with $|X| \ge 2$,
$\mathrm{dist}(f) = \mathrm{cont}(f) \times \mathrm{expan}(f)$. -/
theorem semimetricDistortion_eq_contraction_mul_expansion {X Y : Type*} [Fintype X]
    (hcard : 2 ≤ Fintype.card X) {dX : X → X → ℝ} (hdX : Metric.IsSemimetric dX)
    {dY : Y → Y → ℝ} (hdY : Metric.IsSemimetric dY)
    {f : X → Y} (hf : Function.Injective f) :
    (Metric.semimetricDistortion dX dY f).toReal = contraction dX dY f * expansion dX dY f := by
  have hK : 0 < contraction dX dY f := contraction_pos hcard hdX hdY hf
  have hL : 0 < expansion dX dY f := expansion_pos hcard hdX hdY hf
  have hatt_KL := hasSemimetricDistortion_contraction_mul_expansion hcard hdX hdY hf
  have hnt : Nontrivial X :=
    Fintype.one_lt_card_iff_nontrivial.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hcard)
  have hKL_ge_one : 1 ≤ contraction dX dY f * expansion dX dY f :=
    Metric.HasSemimetricDistortion.one_le hdX hatt_KL
  have hle_ofReal : Metric.semimetricDistortion dX dY f ≤
      ENNReal.ofReal (contraction dX dY f * expansion dX dY f) :=
    Metric.semimetricDistortion_le_ofReal hKL_ge_one hatt_KL
  have hne_top : Metric.semimetricDistortion dX dY f ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_ofReal
  have hub : (Metric.semimetricDistortion dX dY f).toReal ≤
      contraction dX dY f * expansion dX dY f := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_ofReal
    rwa [ENNReal.toReal_ofReal (zero_le_one.trans hKL_ge_one)] at h
  have hatt_opt :=
    Metric.hasSemimetricDistortion_toReal_semimetricDistortion hdX.nonneg hdY.nonneg hne_top
  obtain ⟨s, hs, hbound⟩ := Metric.hasSemimetricDistortion_iff.mp hatt_opt
  have hK_le : contraction dX dY f ≤ s⁻¹ := by
    refine contraction_le_of_forall hcard fun x y hxy ↦ ?_
    have hdy : 0 < dY (f x) (f y) := hdY.pos_of_ne (fun h ↦ hxy (hf h))
    refine (div_le_iff₀ hdy).mpr ?_
    calc dX x y
        = s⁻¹ * (s * dX x y) := by field_simp [hs.ne']
      _ ≤ s⁻¹ * dY (f x) (f y) :=
          mul_le_mul_of_nonneg_left (hbound x y).1 (inv_nonneg.mpr hs.le)
  have hL_le : expansion dX dY f ≤ s * (Metric.semimetricDistortion dX dY f).toReal := by
    refine expansion_le_of_forall hcard fun x y hxy ↦ ?_
    have hdx : 0 < dX x y := hdX.pos_of_ne hxy
    exact (div_le_iff₀ hdx).mpr (hbound x y).2
  have hlb : contraction dX dY f * expansion dX dY f ≤
      (Metric.semimetricDistortion dX dY f).toReal := by
    calc contraction dX dY f * expansion dX dY f
        ≤ s⁻¹ * (s * (Metric.semimetricDistortion dX dY f).toReal) :=
          mul_le_mul hK_le hL_le hL.le (inv_nonneg.mpr hs.le)
      _ = (Metric.semimetricDistortion dX dY f).toReal := by field_simp [hs.ne']
  exact le_antisymm hub hlb

end ContractionExpansion

section CompleteGraphSimplex

/-- **Complete graph metric (`main.tex:385-386`).** The metric on $K_r$ assigning distance $1$
to distinct vertices and $0$ to equal vertices. -/
@[expose] def completeGraphDist (r : ℕ) (i j : Fin r) : ℝ :=
  if i = j then 0 else 1

private noncomputable def simplexC1 (r : ℕ) : ℝ :=
  Real.sqrt 2 * (1 + Real.sqrt r) / (2 * ((r : ℝ) - 1))

private noncomputable def simplexC2 (r : ℕ) : ℝ :=
  (1 / (r : ℝ)) * (simplexC1 r + 1 / Real.sqrt 2)

/-- **Standard simplex embedding of $K_r$ into $\mathbb{R}^{r-1}$ (`main.tex:388-393`).**
For $r \ge 2$, maps $u_i \in \mathrm{Fin}\, r$ to $e_i/\sqrt{2} - C_r \mathbf{1}$ for $i < r - 1$
and $c_r \mathbf{1} - C_r \mathbf{1}$ for $i = r - 1$, where
$c_r = \frac{\sqrt{2}(1 + \sqrt{r})}{2(r - 1)}$ and $C_r = \frac{1}{r}(c_r + \frac{1}{\sqrt{2}})$;
for $r \le 1$, maps to $0$. -/
noncomputable def standardSimplexEmbedding (r : ℕ) (i : Fin r) :
    EuclideanSpace ℝ (Fin (r - 1)) :=
  if _ : 2 ≤ r then
    WithLp.toLp 2 fun k : Fin (r - 1) ↦
      if (i : ℕ) < r - 1 then
        (if (i : ℕ) = (k : ℕ) then 1 / Real.sqrt 2 else 0) - simplexC2 r
      else
        simplexC1 r - simplexC2 r
  else
    0

private lemma standardSimplexEmbedding_apply {r : ℕ} (hr : 2 ≤ r) (i : Fin r) (k : Fin (r - 1)) :
    (standardSimplexEmbedding r i).ofLp k =
      if (i : ℕ) < r - 1 then
        (if (i : ℕ) = (k : ℕ) then 1 / Real.sqrt 2 else 0) - simplexC2 r
      else
        simplexC1 r - simplexC2 r := by
  simp [standardSimplexEmbedding, hr]

private lemma simplexC1_sq_id {r : ℕ} (hr : 2 ≤ r) :
    ((r : ℝ) - 1) * simplexC1 r ^ 2 = Real.sqrt 2 * simplexC1 r + 1 / 2 := by
  have hr_ge : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr1_ne : (r : ℝ) - 1 ≠ 0 := by linarith
  have hsq_r : Real.sqrt r ^ 2 = (r : ℝ) := Real.sq_sqrt (by linarith)
  have hsq_2 : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  dsimp only [simplexC1]
  field_simp [hr1_ne]
  nlinarith [hsq_r, hsq_2]

private lemma simplexC2_sqrt_id {r : ℕ} (hr : 2 ≤ r) :
    simplexC2 r * Real.sqrt r = simplexC1 r := by
  have hr_ge : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_ne : (r : ℝ) ≠ 0 := by linarith
  have hr1_ne : (r : ℝ) - 1 ≠ 0 := by linarith
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hrr : Real.sqrt r * Real.sqrt r = (r : ℝ) := Real.mul_self_sqrt (by linarith)
  have hsq_2 : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  dsimp only [simplexC2, simplexC1]
  field_simp [hr_ne, hr1_ne, hsqrt2_ne]
  rw [hsq_2]
  linear_combination 2 * hrr

private lemma inv_sqrt2_identities :
    (1 / Real.sqrt 2) ^ 2 = 1 / 2 ∧ 2 * (1 / Real.sqrt 2) = Real.sqrt 2 := by
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [one_div, inv_pow, hsq]
    norm_num
  · field_simp [hsqrt2_ne]
    linarith [hsq]

private lemma dist_sq_simplex_lt_last {r : ℕ} (hr : 2 ≤ r) {i : Fin r} (hi : (i : ℕ) < r - 1) :
    dist (standardSimplexEmbedding r i) (standardSimplexEmbedding r ⟨r - 1, by omega⟩) ^ 2 = 1 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  let i' : Fin (r - 1) := ⟨i, hi⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i')]
  have h_at : ((standardSimplexEmbedding r i -
      standardSimplexEmbedding r ⟨r - 1, by omega⟩).ofLp i') ^ 2 =
      (1 / Real.sqrt 2 - simplexC1 r) ^ 2 := by
    rw [WithLp.ofLp_sub, Pi.sub_apply, standardSimplexEmbedding_apply hr,
      standardSimplexEmbedding_apply hr]
    simp only [hi, ↓reduceIte, lt_irrefl, i']
    ring
  have h_off : (∑ k ∈ Finset.univ.erase i',
      ((standardSimplexEmbedding r i -
        standardSimplexEmbedding r ⟨r - 1, by omega⟩).ofLp k) ^ 2) =
      ((r : ℝ) - 2) * simplexC1 r ^ 2 := by
    have hterm : ∀ k ∈ Finset.univ.erase i',
        ((standardSimplexEmbedding r i -
          standardSimplexEmbedding r ⟨r - 1, by omega⟩).ofLp k) ^ 2 = simplexC1 r ^ 2 := by
      intro k hk
      have hne : (i : ℕ) ≠ (k : ℕ) := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h.symm)
      rw [WithLp.ofLp_sub, Pi.sub_apply, standardSimplexEmbedding_apply hr,
        standardSimplexEmbedding_apply hr]
      simp only [hi, hne, ↓reduceIte, lt_irrefl]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i'),
      Finset.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ r - 1),
      Nat.cast_sub (by omega : 1 ≤ r)]
    push_cast
    ring
  rw [h_at, h_off]
  obtain ⟨hsq2, h2div⟩ := inv_sqrt2_identities
  calc (1 / Real.sqrt 2 - simplexC1 r) ^ 2 + ((r : ℝ) - 2) * simplexC1 r ^ 2
      = (1 / Real.sqrt 2) ^ 2 - (2 * (1 / Real.sqrt 2)) * simplexC1 r +
          ((r : ℝ) - 1) * simplexC1 r ^ 2 := by ring
    _ = 1 / 2 - Real.sqrt 2 * simplexC1 r + (Real.sqrt 2 * simplexC1 r + 1 / 2) := by
          rw [hsq2, h2div, simplexC1_sq_id hr]
    _ = 1 := by ring

/-- **Standard simplex embedding isometry (`main.tex:393`).** Distinct vertices of $K_r$ map to
points at Euclidean distance $1$ in $\mathbb{R}^{r-1}$. -/
theorem dist_standardSimplexEmbedding {r : ℕ} {i j : Fin r} (hij : i ≠ j) :
    dist (standardSimplexEmbedding r i) (standardSimplexEmbedding r j) = 1 := by
  have hr : 2 ≤ r := by
    by_contra hlt
    have hle : r ≤ 1 := Nat.lt_succ_iff.mp (Nat.not_le.mp hlt)
    have : Subsingleton (Fin r) := Fin.subsingleton_iff_le_one.mpr hle
    exact hij (Subsingleton.elim i j)
  refine (sq_eq_sq₀ dist_nonneg zero_le_one).mp ?_
  rw [one_pow]
  by_cases hi : (i : ℕ) < r - 1
  · by_cases hj : (j : ℕ) < r - 1
    · rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
      let i' : Fin (r - 1) := ⟨i, hi⟩
      let j' : Fin (r - 1) := ⟨j, hj⟩
      have hij' : i' ≠ j' := fun h ↦
        hij (Fin.ext (congr_arg (Fin.val : Fin (r - 1) → ℕ) h))
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i'),
        ← Finset.add_sum_erase (Finset.univ.erase i') _
          (Finset.mem_erase.mpr ⟨hij'.symm, Finset.mem_univ j'⟩)]
      have hne_ij : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
      have hne_ji : (j : ℕ) ≠ (i : ℕ) := hne_ij.symm
      have h_i : ((standardSimplexEmbedding r i - standardSimplexEmbedding r j).ofLp i') ^ 2 =
          1 / 2 := by
        rw [WithLp.ofLp_sub, Pi.sub_apply, standardSimplexEmbedding_apply hr,
          standardSimplexEmbedding_apply hr]
        simp only [hi, hj, hne_ji, ↓reduceIte, i']
        ring_nf
        rw [inv_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      have h_j : ((standardSimplexEmbedding r i - standardSimplexEmbedding r j).ofLp j') ^ 2 =
          1 / 2 := by
        rw [WithLp.ofLp_sub, Pi.sub_apply, standardSimplexEmbedding_apply hr,
          standardSimplexEmbedding_apply hr]
        simp only [hi, hj, hne_ij, ↓reduceIte, j']
        ring_nf
        rw [inv_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      have h_rest : (∑ k ∈ (Finset.univ.erase i').erase j',
          ((standardSimplexEmbedding r i - standardSimplexEmbedding r j).ofLp k) ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkj : k ≠ j' := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i' := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hik : (i : ℕ) ≠ (k : ℕ) := fun h ↦ hki (Fin.ext h.symm)
        have hjk : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hkj (Fin.ext h.symm)
        rw [WithLp.ofLp_sub, Pi.sub_apply, standardSimplexEmbedding_apply hr,
          standardSimplexEmbedding_apply hr]
        simp only [hi, hj, hik, hjk, ↓reduceIte]
        ring
      rw [h_i, h_j, h_rest]
      norm_num
    · have hjlt : (j : ℕ) < r := j.2
      have hj_eq : j = ⟨r - 1, by omega⟩ := Fin.ext (show (j : ℕ) = r - 1 by omega)
      rw [hj_eq]
      exact dist_sq_simplex_lt_last hr hi
  · have hilt : (i : ℕ) < r := i.2
    have hi_eq : i = ⟨r - 1, by omega⟩ := Fin.ext (show (i : ℕ) = r - 1 by omega)
    have hjlt : (j : ℕ) < r := j.2
    have hjne : (j : ℕ) ≠ r - 1 := fun h ↦ hij (hi_eq.trans (Fin.ext h.symm))
    have hj : (j : ℕ) < r - 1 := by omega
    rw [hi_eq, dist_comm]
    exact dist_sq_simplex_lt_last hr hj

/-- **Norm squared of the standard simplex vertices (`main.tex:393`).** For $r \ge 1$ and every
$i \in \mathrm{Fin}\, r$, $\|\phi(u_i)\|_2^2 = \frac{1}{2}(1 - \frac{1}{r})$. -/
theorem norm_sq_standardSimplexEmbedding {r : ℕ} (hr : 1 ≤ r) (i : Fin r) :
    ‖standardSimplexEmbedding r i‖ ^ 2 = (1 - 1 / (r : ℝ)) / 2 := by
  by_cases hr2 : 2 ≤ r
  · have h_last : ‖standardSimplexEmbedding r ⟨r - 1, by omega⟩‖ ^ 2 = (1 - 1 / (r : ℝ)) / 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hterm : ∀ k : Fin (r - 1),
          ((standardSimplexEmbedding r ⟨r - 1, by omega⟩).ofLp k) ^ 2 =
            (simplexC1 r - simplexC2 r) ^ 2 := by
        intro k
        rw [standardSimplexEmbedding_apply hr2]
        simp
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ r)]
      push_cast
      have hr_ge : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
      have hr_ne : (r : ℝ) ≠ 0 := by linarith
      have hr1_ne : (r : ℝ) - 1 ≠ 0 := by linarith
      have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hsq_r : Real.sqrt r ^ 2 = (r : ℝ) := Real.sq_sqrt (by linarith)
      have hsq_2 : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
      dsimp only [simplexC2, simplexC1]
      field_simp [hr_ne, hr1_ne, hsqrt2_ne]
      rw [hsq_2]
      have hdiff : (r : ℝ) * 2 * (1 + Real.sqrt r) - (2 * (1 + Real.sqrt r) + ((r : ℝ) - 1) * 2) =
          2 * ((r : ℝ) - 1) * Real.sqrt r := by ring
      rw [hdiff]
      calc (2 * ((r : ℝ) - 1) * Real.sqrt r) ^ 2
          = 4 * ((r : ℝ) - 1) ^ 2 * Real.sqrt r ^ 2 := by ring
        _ = 4 * ((r : ℝ) - 1) ^ 2 * (r : ℝ) := by rw [hsq_r]
        _ = (r : ℝ) * ((r : ℝ) - 1) ^ 2 * 2 * 2 := by ring
    by_cases hi : (i : ℕ) < r - 1
    · rw [← h_last, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      let i' : Fin (r - 1) := ⟨i, hi⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i')]
      have h_at : ((standardSimplexEmbedding r i).ofLp i') ^ 2 =
          (1 / Real.sqrt 2 - simplexC2 r) ^ 2 := by
        rw [standardSimplexEmbedding_apply hr2]
        simp [hi, i']
      have h_off : (∑ k ∈ Finset.univ.erase i', ((standardSimplexEmbedding r i).ofLp k) ^ 2) =
          ((r : ℝ) - 2) * simplexC2 r ^ 2 := by
        have hterm : ∀ k ∈ Finset.univ.erase i',
            ((standardSimplexEmbedding r i).ofLp k) ^ 2 = simplexC2 r ^ 2 := by
          intro k hk
          have hne : (i : ℕ) ≠ (k : ℕ) := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h.symm)
          rw [standardSimplexEmbedding_apply hr2]
          simp only [hi, hne, ↓reduceIte]
          ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i'), Finset.card_fin, nsmul_eq_mul,
          Nat.cast_sub (by omega : 1 ≤ r - 1), Nat.cast_sub (by omega : 1 ≤ r)]
        push_cast
        ring
      have h_last_sum : (∑ k : Fin (r - 1),
          ((standardSimplexEmbedding r ⟨r - 1, by omega⟩).ofLp k) ^ 2) =
          ((r : ℝ) - 1) * (simplexC1 r - simplexC2 r) ^ 2 := by
        have hterm : ∀ k : Fin (r - 1),
            ((standardSimplexEmbedding r ⟨r - 1, by omega⟩).ofLp k) ^ 2 =
              (simplexC1 r - simplexC2 r) ^ 2 := by
          intro k
          rw [standardSimplexEmbedding_apply hr2]
          simp
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_sub (by omega : 1 ≤ r)]
        push_cast
        ring
      rw [h_at, h_off, h_last_sum]
      obtain ⟨hsq2, h2div⟩ := inv_sqrt2_identities
      have hC12 : 2 * ((r : ℝ) - 1) * simplexC1 r = Real.sqrt 2 * (1 + Real.sqrt r) := by
        have hr_ge : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
        have hr1_ne : (r : ℝ) - 1 ≠ 0 := by linarith
        dsimp only [simplexC1]
        field_simp [hr1_ne]
      calc (1 / Real.sqrt 2 - simplexC2 r) ^ 2 + ((r : ℝ) - 2) * simplexC2 r ^ 2
          = (1 / Real.sqrt 2) ^ 2 - (2 * (1 / Real.sqrt 2)) * simplexC2 r +
              ((r : ℝ) - 1) * simplexC2 r ^ 2 := by ring
        _ = 1 / 2 - Real.sqrt 2 * simplexC2 r + ((r : ℝ) - 1) * simplexC2 r ^ 2 := by
              rw [hsq2, h2div]
        _ = 1 / 2 + simplexC2 r * (2 * ((r : ℝ) - 1) * simplexC1 r - Real.sqrt 2) -
              ((r : ℝ) - 1) * simplexC1 r ^ 2 +
              ((r : ℝ) - 1) * (simplexC1 r - simplexC2 r) ^ 2 := by ring
        _ = 1 / 2 + simplexC2 r * (Real.sqrt 2 * (1 + Real.sqrt r) - Real.sqrt 2) -
              (Real.sqrt 2 * simplexC1 r + 1 / 2) +
              ((r : ℝ) - 1) * (simplexC1 r - simplexC2 r) ^ 2 := by
              rw [hC12, simplexC1_sq_id hr2]
        _ = Real.sqrt 2 * (simplexC2 r * Real.sqrt r - simplexC1 r) +
              ((r : ℝ) - 1) * (simplexC1 r - simplexC2 r) ^ 2 := by ring
        _ = ((r : ℝ) - 1) * (simplexC1 r - simplexC2 r) ^ 2 := by
              rw [simplexC2_sqrt_id hr2, sub_self, mul_zero, zero_add]
    · have hilt : (i : ℕ) < r := i.2
      have hi_eq : i = ⟨r - 1, by omega⟩ := Fin.ext (show (i : ℕ) = r - 1 by omega)
      rw [hi_eq]
      exact h_last
  · have hr1 : r = 1 := by omega
    subst hr1
    simp [standardSimplexEmbedding]

end CompleteGraphSimplex

section BipartiteGraph

/-- **Vertex set of the complete bipartite graph $K_{m,n}$ (`main.tex:383`).**
$X = \{u_1, \dots, u_m\} \sqcup \{v_1, \dots, v_n\}$. -/
abbrev KmnVertex (m n : ℕ) := Fin m ⊕ Fin n

/-- **Graph metric on $K_{m,n}$ (`main.tex:383`).** Distance is $0$ on equal vertices, $2$ on
distinct vertices in the same part, and $1$ between vertices in opposite parts. -/
@[expose] def kmnDist (m n : ℕ) (u v : KmnVertex m n) : ℝ :=
  match u, v with
  | Sum.inl i, Sum.inl j => if i = j then 0 else 2
  | Sum.inr i, Sum.inr j => if i = j then 0 else 2
  | Sum.inl _, Sum.inr _ => 1
  | Sum.inr _, Sum.inl _ => 1

@[simp]
theorem kmnDist_self (m n : ℕ) (u : KmnVertex m n) : kmnDist m n u u = 0 := by
  cases u <;> simp [kmnDist]

@[simp]
theorem kmnDist_inl_inr (m n : ℕ) (i : Fin m) (j : Fin n) :
    kmnDist m n (Sum.inl i) (Sum.inr j) = 1 := rfl

@[simp]
theorem kmnDist_inr_inl (m n : ℕ) (i : Fin n) (j : Fin m) :
    kmnDist m n (Sum.inr i) (Sum.inl j) = 1 := rfl

/-- **Semimetric property of $K_{m,n}$ (`main.tex:383`).** The graph distance `kmnDist m n` is a
semimetric for all $m, n \in \mathbb{N}$. -/
theorem kmnDist_isSemimetric (m n : ℕ) : Metric.IsSemimetric (kmnDist m n) := by
  rw [Metric.isSemimetric_iff]
  refine ⟨fun u v ↦ ?_, fun u v ↦ ?_, fun u v ↦ ?_⟩
  · cases u <;> cases v <;> simp only [kmnDist]
    · split_ifs <;> norm_num
    · norm_num
    · norm_num
    · split_ifs <;> norm_num
  · cases u with
    | inl i =>
      cases v with
      | inl j =>
        simp only [kmnDist, Sum.inl.injEq]
        split_ifs with h <;> simp [h]
      | inr j => simp [kmnDist]
    | inr i =>
      cases v with
      | inl j => simp [kmnDist]
      | inr j =>
        simp only [kmnDist, Sum.inr.injEq]
        split_ifs with h <;> simp [h]
  · cases u with
    | inl i =>
      cases v with
      | inl j =>
        simp only [kmnDist]
        split_ifs with h1 h2 <;> simp_all
      | inr j => rfl
    | inr i =>
      cases v with
      | inl j => rfl
      | inr j =>
        simp only [kmnDist]
        split_ifs with h1 h2 <;> simp_all

/-- **Witness vector for $K_{m,n}$ (`main.tex:404-406`).** $\xi(u_i) = 1/m$ and
$\xi(v_j) = -1/n$. -/
@[expose] noncomputable def kmnWitnessVec (m n : ℕ) (u : KmnVertex m n) : ℝ :=
  match u with
  | Sum.inl _ => 1 / (m : ℝ)
  | Sum.inr _ => -(1 / (n : ℝ))

@[simp]
theorem kmnWitnessVec_inl (m n : ℕ) (i : Fin m) :
    kmnWitnessVec m n (Sum.inl i) = 1 / (m : ℝ) := rfl

@[simp]
theorem kmnWitnessVec_inr (m n : ℕ) (j : Fin n) :
    kmnWitnessVec m n (Sum.inr j) = -(1 / (n : ℝ)) := rfl

/-- **Lemma 4.2 (`Kmn Poly Eq`, `main.tex:398-401`).** The rank-$1$ matrix $Q_{u,v} = \xi(u)\xi(v)$
on $K_{m,n}$ with $Q_{u_i, u_j} = 1/m^2$, $Q_{v_i, v_j} = 1/n^2$, and
$Q_{u_i, v_j} = Q_{v_j, u_i} = -1/(mn)$. -/
@[expose] noncomputable def kmnWitnessMatrix (m n : ℕ) :
    Matrix (KmnVertex m n) (KmnVertex m n) ℝ :=
  Matrix.of fun u v ↦ kmnWitnessVec m n u * kmnWitnessVec m n v

@[simp]
theorem kmnWitnessMatrix_apply (m n : ℕ) (u v : KmnVertex m n) :
    kmnWitnessMatrix m n u v = kmnWitnessVec m n u * kmnWitnessVec m n v := rfl

/-- **Lemma 4.2 (`Kmn Poly Eq`, `main.tex:401`).** For $m, n \ge 1$, the witness matrix $Q$ lies
in $\mathcal{O}_{m+n}(\mathbb{R})$. -/
theorem kmnWitnessMatrix_isCenteredPosSemidef {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (kmnWitnessMatrix m n).IsCenteredPosSemidef := by
  refine Matrix.IsCenteredPosSemidef.of_vecMulVec ?_
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Fintype.sum_sum_type]
  simp only [kmnWitnessVec_inl, kmnWitnessVec_inr, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hm_ne, hn_ne]
  ring

/-- Non-vanishing of `kmnWitnessMatrix m n` for $m, n \ge 1$. -/
theorem kmnWitnessMatrix_ne_zero {m n : ℕ} (hm : 1 ≤ m) (_ : 1 ≤ n) :
    kmnWitnessMatrix m n ≠ 0 := by
  intro h0
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := congr_fun (congr_fun h0 (Sum.inl ⟨0, hm⟩)) (Sum.inl ⟨0, hm⟩)
  simp [hm_ne] at h

private lemma kmnWitnessMatrix_pos_and_neg_quad {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (p : ℝ) :
    (∑ u : KmnVertex m n, ∑ v : KmnVertex m n,
        if 0 < kmnWitnessMatrix m n u v then
          Metric.semimetricDistPow (kmnDist m n) p u v * kmnWitnessMatrix m n u v
        else 0) =
      2 * (1 - (1 / (m : ℝ) + 1 / (n : ℝ)) / 2) * (2 : ℝ) ^ p ∧
    (∑ u : KmnVertex m n, ∑ v : KmnVertex m n,
        if kmnWitnessMatrix m n u v < 0 then
          Metric.semimetricDistPow (kmnDist m n) p u v * kmnWitnessMatrix m n u v
        else 0) = -2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  refine ⟨?_, ?_⟩
  · rw [Fintype.sum_sum_type]
    simp_rw [Fintype.sum_sum_type]
    have hll : (∑ i : Fin m, ∑ j : Fin m,
        if 0 < kmnWitnessMatrix m n (Sum.inl i) (Sum.inl j) then
          Metric.semimetricDistPow (kmnDist m n) p (Sum.inl i) (Sum.inl j) *
            kmnWitnessMatrix m n (Sum.inl i) (Sum.inl j)
        else 0) = (1 - 1 / (m : ℝ)) * (2 : ℝ) ^ p := by
      have hpos : ∀ i j : Fin m, 0 < kmnWitnessMatrix m n (Sum.inl i) (Sum.inl j) := fun _ _ ↦ by
        simp only [kmnWitnessMatrix_apply, kmnWitnessVec_inl]
        positivity
      simp only [hpos, ↓reduceIte]
      have hrow : ∀ i : Fin m, (∑ j : Fin m,
          Metric.semimetricDistPow (kmnDist m n) p (Sum.inl i) (Sum.inl j) *
            kmnWitnessMatrix m n (Sum.inl i) (Sum.inl j)) =
          ((m : ℝ) - 1) * (2 : ℝ) ^ p * (1 / (m : ℝ) ^ 2) := by
        intro i
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hdiag : Metric.semimetricDistPow (kmnDist m n) p (Sum.inl i) (Sum.inl i) *
            kmnWitnessMatrix m n (Sum.inl i) (Sum.inl i) = 0 := by simp
        have hoff : ∀ j ∈ Finset.univ.erase i,
            Metric.semimetricDistPow (kmnDist m n) p (Sum.inl i) (Sum.inl j) *
              kmnWitnessMatrix m n (Sum.inl i) (Sum.inl j) =
            (2 : ℝ) ^ p * (1 / (m : ℝ) ^ 2) := by
          intro j hj
          have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          have hd : kmnDist m n (Sum.inl i) (Sum.inl j) = 2 := by simp [kmnDist, hij]
          rw [Metric.semimetricDistPow_of_ne_zero (by rw [hd]; norm_num), hd,
            kmnWitnessMatrix_apply, kmnWitnessVec_inl, kmnWitnessVec_inl]
          ring
        rw [hdiag, zero_add, Finset.sum_congr rfl hoff, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, nsmul_eq_mul,
          Nat.cast_sub hm]
        push_cast
        ring
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_ne]
    have hrr : (∑ i : Fin n, ∑ j : Fin n,
        if 0 < kmnWitnessMatrix m n (Sum.inr i) (Sum.inr j) then
          Metric.semimetricDistPow (kmnDist m n) p (Sum.inr i) (Sum.inr j) *
            kmnWitnessMatrix m n (Sum.inr i) (Sum.inr j)
        else 0) = (1 - 1 / (n : ℝ)) * (2 : ℝ) ^ p := by
      have hpos : ∀ i j : Fin n, 0 < kmnWitnessMatrix m n (Sum.inr i) (Sum.inr j) := fun _ _ ↦ by
        simp only [kmnWitnessMatrix_apply, kmnWitnessVec_inr, neg_mul_neg]
        positivity
      simp only [hpos, ↓reduceIte]
      have hrow : ∀ i : Fin n, (∑ j : Fin n,
          Metric.semimetricDistPow (kmnDist m n) p (Sum.inr i) (Sum.inr j) *
            kmnWitnessMatrix m n (Sum.inr i) (Sum.inr j)) =
          ((n : ℝ) - 1) * (2 : ℝ) ^ p * (1 / (n : ℝ) ^ 2) := by
        intro i
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hdiag : Metric.semimetricDistPow (kmnDist m n) p (Sum.inr i) (Sum.inr i) *
            kmnWitnessMatrix m n (Sum.inr i) (Sum.inr i) = 0 := by simp
        have hoff : ∀ j ∈ Finset.univ.erase i,
            Metric.semimetricDistPow (kmnDist m n) p (Sum.inr i) (Sum.inr j) *
              kmnWitnessMatrix m n (Sum.inr i) (Sum.inr j) =
            (2 : ℝ) ^ p * (1 / (n : ℝ) ^ 2) := by
          intro j hj
          have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          have hd : kmnDist m n (Sum.inr i) (Sum.inr j) = 2 := by simp [kmnDist, hij]
          rw [Metric.semimetricDistPow_of_ne_zero (by rw [hd]; norm_num), hd,
            kmnWitnessMatrix_apply, kmnWitnessVec_inr, kmnWitnessVec_inr]
          ring
        rw [hdiag, zero_add, Finset.sum_congr rfl hoff, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, nsmul_eq_mul,
          Nat.cast_sub hn]
        push_cast
        ring
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_ne]
    have hlr : ∀ (i : Fin m) (j : Fin n),
        ¬ 0 < kmnWitnessMatrix m n (Sum.inl i) (Sum.inr j) := fun _ _ ↦ by
      simp only [kmnWitnessMatrix_apply, kmnWitnessVec_inl, kmnWitnessVec_inr, not_lt]
      have : 0 ≤ (1 / (m : ℝ)) * (1 / (n : ℝ)) := by positivity
      linarith
    have hrl : ∀ (i : Fin n) (j : Fin m),
        ¬ 0 < kmnWitnessMatrix m n (Sum.inr i) (Sum.inl j) := fun _ _ ↦ by
      simp only [kmnWitnessMatrix_apply, kmnWitnessVec_inl, kmnWitnessVec_inr, not_lt]
      have : 0 ≤ (1 / (n : ℝ)) * (1 / (m : ℝ)) := by positivity
      linarith
    simp only [hlr, hrl, ↓reduceIte, Finset.sum_const_zero, add_zero, zero_add]
    rw [hll, hrr]
    ring
  · rw [Fintype.sum_sum_type]
    simp_rw [Fintype.sum_sum_type]
    have hll : ∀ i j : Fin m, ¬ kmnWitnessMatrix m n (Sum.inl i) (Sum.inl j) < 0 := fun _ _ ↦ by
      simp only [kmnWitnessMatrix_apply, kmnWitnessVec_inl, not_lt]
      positivity
    have hrr : ∀ i j : Fin n, ¬ kmnWitnessMatrix m n (Sum.inr i) (Sum.inr j) < 0 := fun _ _ ↦ by
      simp only [kmnWitnessMatrix_apply, kmnWitnessVec_inr, neg_mul_neg, not_lt]
      positivity
    have hlr_neg : ∀ (i : Fin m) (j : Fin n),
        kmnWitnessMatrix m n (Sum.inl i) (Sum.inr j) < 0 := fun _ _ ↦ by
      simp only [kmnWitnessMatrix_apply, kmnWitnessVec_inl, kmnWitnessVec_inr]
      have : 0 < (1 / (m : ℝ)) * (1 / (n : ℝ)) := by positivity
      linarith
    have hrl_neg : ∀ (i : Fin n) (j : Fin m),
        kmnWitnessMatrix m n (Sum.inr i) (Sum.inl j) < 0 := fun _ _ ↦ by
      simp only [kmnWitnessMatrix_apply, kmnWitnessVec_inl, kmnWitnessVec_inr]
      have : 0 < (1 / (n : ℝ)) * (1 / (m : ℝ)) := by positivity
      linarith
    simp only [hll, hrr, hlr_neg, hrl_neg, ↓reduceIte, Finset.sum_const_zero, add_zero, zero_add]
    have hd_lr : ∀ (i : Fin m) (j : Fin n),
        Metric.semimetricDistPow (kmnDist m n) p (Sum.inl i) (Sum.inr j) = 1 := fun _ _ ↦ by
      rw [Metric.semimetricDistPow_of_ne_zero (by simp), kmnDist_inl_inr, Real.one_rpow]
    have hd_rl : ∀ (i : Fin n) (j : Fin m),
        Metric.semimetricDistPow (kmnDist m n) p (Sum.inr i) (Sum.inl j) = 1 := fun _ _ ↦ by
      rw [Metric.semimetricDistPow_of_ne_zero (by simp), kmnDist_inr_inl, Real.one_rpow]
    simp only [hd_lr, hd_rl, one_mul, kmnWitnessMatrix_apply, kmnWitnessVec_inl, kmnWitnessVec_inr,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_ne, hn_ne]
    ring

private lemma distortedQuad_kmnWitnessMatrix {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (p C : ℝ) :
    Metric.distortedQuad (Metric.semimetricDistPow (kmnDist m n) p) C (kmnWitnessMatrix m n) =
      2 * ((2 : ℝ) ^ p * (1 - (1 / (m : ℝ) + 1 / (n : ℝ)) / 2) - C ^ 2) := by
  rw [Metric.distortedQuad_def]
  obtain ⟨hpos, hneg⟩ := kmnWitnessMatrix_pos_and_neg_quad hm hn p
  rw [hpos, hneg]
  ring

private lemma llrRatio_kmnWitnessMatrix {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (p : ℝ) :
    Matrix.llrRatio (Metric.semimetricDistPow (kmnDist m n) (p / 2)) (kmnWitnessMatrix m n) =
      (2 : ℝ) ^ p * (1 - (1 / (m : ℝ) + 1 / (n : ℝ)) / 2) := by
  rw [Matrix.llrRatio_def]
  have hpow : ∀ u v : KmnVertex m n,
      Metric.semimetricDistPow (kmnDist m n) (p / 2) u v ^ 2 =
        Metric.semimetricDistPow (kmnDist m n) p u v := fun u v ↦ by
    rw [Metric.semimetricDistPow_div_two_sq p ((kmnDist_isSemimetric m n).nonneg u v)]
  simp_rw [hpow]
  obtain ⟨hpos, hneg⟩ := kmnWitnessMatrix_pos_and_neg_quad hm hn p
  rw [hpos, hneg]
  ring

/-- **Supremal $p$-negative type exponent of $K_{m,n}$ (`main.tex:411`).**
$\wp_{m,n} = \log_2\left(\frac{2mn}{2mn - m - n}\right)$. -/
noncomputable def kmnSupremalExponent (m n : ℕ) : ℝ :=
  Real.logb 2 ((2 * (m : ℝ) * n) / (2 * (m : ℝ) * n - m - n))

/-- **Optimal Euclidean embedding of $K_{m,n}$ (`main.tex:415-419`).** Sends $u_i$ to
$(x_i, 0_{n-1})$ and $v_j$ to $(0_{m-1}, y_j)$ in
$\mathbb{R}^{m-1} \oplus \mathbb{R}^{n-1} \cong \mathbb{R}^{(m-1)+(n-1)}$. -/
noncomputable def kmnEmbedding (m n : ℕ) (u : KmnVertex m n) :
    EuclideanSpace ℝ (Fin ((m - 1) + (n - 1))) :=
  WithLp.toLp 2 (Fin.addCases
    (fun k : Fin (m - 1) ↦ match u with
      | Sum.inl i => (standardSimplexEmbedding m i).ofLp k
      | Sum.inr _ => 0)
    (fun k : Fin (n - 1) ↦ match u with
      | Sum.inl _ => 0
      | Sum.inr j => (standardSimplexEmbedding n j).ofLp k))

private lemma dist_kmnEmbedding_inl_inl {m n : ℕ} {i j : Fin m} (hij : i ≠ j) :
    dist (kmnEmbedding m n (Sum.inl i)) (kmnEmbedding m n (Sum.inl j)) = 1 := by
  refine (sq_eq_sq₀ dist_nonneg zero_le_one).mp ?_
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add, one_pow]
  have h1 : (∑ k : Fin (m - 1),
      ((kmnEmbedding m n (Sum.inl i) - kmnEmbedding m n (Sum.inl j)).ofLp
        (Fin.castAdd (n - 1) k)) ^ 2) =
      dist (standardSimplexEmbedding m i) (standardSimplexEmbedding m j) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [kmnEmbedding, Fin.addCases_left]
  have h2 : (∑ k : Fin (n - 1),
      ((kmnEmbedding m n (Sum.inl i) - kmnEmbedding m n (Sum.inl j)).ofLp
        (Fin.natAdd (m - 1) k)) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [kmnEmbedding, Fin.addCases_right]
  rw [h1, h2, add_zero, dist_standardSimplexEmbedding hij, one_pow]

private lemma dist_kmnEmbedding_inr_inr {m n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    dist (kmnEmbedding m n (Sum.inr i)) (kmnEmbedding m n (Sum.inr j)) = 1 := by
  refine (sq_eq_sq₀ dist_nonneg zero_le_one).mp ?_
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add, one_pow]
  have h1 : (∑ k : Fin (m - 1),
      ((kmnEmbedding m n (Sum.inr i) - kmnEmbedding m n (Sum.inr j)).ofLp
        (Fin.castAdd (n - 1) k)) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [kmnEmbedding, Fin.addCases_left]
  have h2 : (∑ k : Fin (n - 1),
      ((kmnEmbedding m n (Sum.inr i) - kmnEmbedding m n (Sum.inr j)).ofLp
        (Fin.natAdd (m - 1) k)) ^ 2) =
      dist (standardSimplexEmbedding n i) (standardSimplexEmbedding n j) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [kmnEmbedding, Fin.addCases_right]
  rw [h1, h2, zero_add, dist_standardSimplexEmbedding hij, one_pow]

private lemma dist_kmnEmbedding_inl_inr {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (i : Fin m) (j : Fin n) :
    dist (kmnEmbedding m n (Sum.inl i)) (kmnEmbedding m n (Sum.inr j)) =
      Real.sqrt (1 - (1 / (m : ℝ) + 1 / (n : ℝ)) / 2) := by
  have hnonneg : 0 ≤ 1 - (1 / (m : ℝ) + 1 / (n : ℝ)) / 2 := by
    have hm1 : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hm) (Nat.cast_nonneg m)
    have hn1 : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn) (Nat.cast_nonneg n)
    linarith
  refine (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp ?_
  rw [Real.sq_sqrt hnonneg, dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add]
  have h1 : (∑ k : Fin (m - 1),
      ((kmnEmbedding m n (Sum.inl i) - kmnEmbedding m n (Sum.inr j)).ofLp
        (Fin.castAdd (n - 1) k)) ^ 2) =
      ‖standardSimplexEmbedding m i‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [kmnEmbedding, Fin.addCases_left]
  have h2 : (∑ k : Fin (n - 1),
      ((kmnEmbedding m n (Sum.inl i) - kmnEmbedding m n (Sum.inr j)).ofLp
        (Fin.natAdd (m - 1) k)) ^ 2) =
      ‖standardSimplexEmbedding n j‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [kmnEmbedding, Fin.addCases_right]
  rw [h1, h2, norm_sq_standardSimplexEmbedding hm i, norm_sq_standardSimplexEmbedding hn j]
  ring

private lemma kmn_const_bounds {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : 3 ≤ m + n) :
    0 < 1 - (1 / (m : ℝ) + 1 / (n : ℝ)) / 2 ∧
    0 < kmnSupremalExponent m n ∧
    (2 : ℝ) ^ kmnSupremalExponent m n = (1 - (1 / (m : ℝ) + 1 / (n : ℝ)) / 2)⁻¹ ∧
    (2 : ℝ) ^ (kmnSupremalExponent m n / 2) *
      Real.sqrt (1 - (1 / (m : ℝ) + 1 / (n : ℝ)) / 2) = 1 := by
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmn_ge : (3 : ℝ) ≤ (m : ℝ) + (n : ℝ) := by exact_mod_cast hmn
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hden_pos : 0 < 2 * (m : ℝ) * n - m - n := by nlinarith
  have hnum_gt_den : 2 * (m : ℝ) * n - m - n < 2 * (m : ℝ) * n := by linarith
  have hA_eq : 1 - (1 / (m : ℝ) + 1 / (n : ℝ)) / 2 =
      (2 * (m : ℝ) * n - m - n) / (2 * (m : ℝ) * n) := by
    field_simp [hm_pos.ne', hn_pos.ne']
    ring
  have hA_pos : 0 < 1 - (1 / (m : ℝ) + 1 / (n : ℝ)) / 2 := by
    rw [hA_eq]
    exact div_pos hden_pos (by positivity)
  have hratio_gt_one : 1 < (2 * (m : ℝ) * n) / (2 * (m : ℝ) * n - m - n) :=
    (one_lt_div hden_pos).mpr hnum_gt_den
  have hwp_pos : 0 < kmnSupremalExponent m n :=
    Real.logb_pos (by norm_num : (1 : ℝ) < 2) hratio_gt_one
  have h2wp : (2 : ℝ) ^ kmnSupremalExponent m n = (1 - (1 / (m : ℝ) + 1 / (n : ℝ)) / 2)⁻¹ := by
    rw [kmnSupremalExponent,
      Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) (by linarith),
      hA_eq, inv_div]
  have hprod_one : (2 : ℝ) ^ (kmnSupremalExponent m n / 2) *
      Real.sqrt (1 - (1 / (m : ℝ) + 1 / (n : ℝ)) / 2) = 1 := by
    refine (sq_eq_sq₀ (by positivity) zero_le_one).mp ?_
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (kmnSupremalExponent m n / 2)) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hA_pos.le, one_pow]
    have hexp : kmnSupremalExponent m n / 2 * (2 : ℕ) = kmnSupremalExponent m n := by
      push_cast; ring
    rw [hexp, h2wp, inv_mul_cancel₀ hA_pos.ne']
  exact ⟨hA_pos, hwp_pos, h2wp, hprod_one⟩

private lemma kmnEmbedding_injective {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : 3 ≤ m + n) :
    Function.Injective (kmnEmbedding m n) := by
  obtain ⟨hA_pos, _, _, _⟩ := kmn_const_bounds hm hn hmn
  intro u v huv
  cases u with
  | inl i =>
    cases v with
    | inl j =>
      by_cases hij : i = j
      · rw [hij]
      · have hd := dist_kmnEmbedding_inl_inl (n := n) hij
        rw [huv, dist_self] at hd
        norm_num at hd
    | inr j =>
      have hd := dist_kmnEmbedding_inl_inr hm hn i j
      rw [huv, dist_self] at hd
      exact absurd hd.symm (Real.sqrt_pos.mpr hA_pos).ne'
  | inr i =>
    cases v with
    | inl j =>
      have hd := dist_kmnEmbedding_inl_inr hm hn j i
      rw [dist_comm, huv, dist_self] at hd
      exact absurd hd.symm (Real.sqrt_pos.mpr hA_pos).ne'
    | inr j =>
      by_cases hij : i = j
      · rw [hij]
      · have hd := dist_kmnEmbedding_inr_inr (m := m) hij
        rw [huv, dist_self] at hd
        norm_num at hd

private lemma kmnEmbedding_semimetricDistortion {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : 3 ≤ m + n) {p : ℝ} (hp : kmnSupremalExponent m n ≤ p) :
    (Metric.semimetricDistortion (Metric.semimetricDistPow (kmnDist m n) (p / 2)) dist
      (kmnEmbedding m n)).toReal =
      (2 : ℝ) ^ (p / 2) * Real.sqrt (1 - (1 / (m : ℝ) + 1 / (n : ℝ)) / 2) := by
  obtain ⟨hA_pos, _, h2wp, _⟩ := kmn_const_bounds hm hn hmn
  set A := 1 - (1 / (m : ℝ) + 1 / (n : ℝ)) / 2
  have hsqrtA_pos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA_pos
  have h2p_ge : A⁻¹ ≤ (2 : ℝ) ^ p := by
    rw [← h2wp]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp
  have h2p2_sq : ((2 : ℝ) ^ (p / 2)) ^ 2 = (2 : ℝ) ^ p := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (p / 2)) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; push_cast; ring
  have hsqrtA_ge : ((2 : ℝ) ^ (p / 2))⁻¹ ≤ Real.sqrt A := by
    refine (sq_le_sq₀ (by positivity) hsqrtA_pos.le).mp ?_
    rw [inv_pow, h2p2_sq, Real.sq_sqrt hA_pos.le]
    exact inv_le_of_inv_le₀ hA_pos h2p_ge
  have hprod_ge_one : 1 ≤ (2 : ℝ) ^ (p / 2) * Real.sqrt A := by
    calc (1 : ℝ) = (2 : ℝ) ^ (p / 2) * ((2 : ℝ) ^ (p / 2))⁻¹ :=
          (mul_inv_cancel₀ (by positivity)).symm
      _ ≤ (2 : ℝ) ^ (p / 2) * Real.sqrt A :=
          mul_le_mul_of_nonneg_left hsqrtA_ge (by positivity)
  have hcard : 2 ≤ Fintype.card (KmnVertex m n) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  have hdp : Metric.IsSemimetric (Metric.semimetricDistPow (kmnDist m n) (p / 2)) :=
    (kmnDist_isSemimetric m n).semimetricDistPow (p / 2)
  rw [semimetricDistortion_eq_contraction_mul_expansion hcard hdp (Metric.isSemimetric_dist _)
    (kmnEmbedding_injective hm hn hmn)]
  have hexp : expansion (Metric.semimetricDistPow (kmnDist m n) (p / 2)) dist (kmnEmbedding m n) =
      Real.sqrt A := by
    refine le_antisymm ?_ ?_
    · refine expansion_le_of_forall hcard fun u v huv ↦ ?_
      cases u with
      | inl i =>
        cases v with
        | inl j =>
          have hij : i ≠ j := fun h ↦ huv (congr_arg Sum.inl h)
          have hd : kmnDist m n (Sum.inl i) (Sum.inl j) = 2 := by simp [kmnDist, hij]
          rw [dist_kmnEmbedding_inl_inl hij,
            Metric.semimetricDistPow_of_ne_zero (by rw [hd]; norm_num), hd, one_div]
          exact hsqrtA_ge
        | inr j =>
          rw [dist_kmnEmbedding_inl_inr hm hn i j,
            Metric.semimetricDistPow_of_ne_zero (by simp), kmnDist_inl_inr, Real.one_rpow,
            div_one]
      | inr i =>
        cases v with
        | inl j =>
          rw [dist_comm, dist_kmnEmbedding_inl_inr hm hn j i,
            Metric.semimetricDistPow_of_ne_zero (by simp), kmnDist_inr_inl, Real.one_rpow,
            div_one]
        | inr j =>
          have hij : i ≠ j := fun h ↦ huv (congr_arg Sum.inr h)
          have hd : kmnDist m n (Sum.inr i) (Sum.inr j) = 2 := by simp [kmnDist, hij]
          rw [dist_kmnEmbedding_inr_inr hij,
            Metric.semimetricDistPow_of_ne_zero (by rw [hd]; norm_num), hd, one_div]
          exact hsqrtA_ge
    · let u₀ : KmnVertex m n := Sum.inl ⟨0, hm⟩
      let v₀ : KmnVertex m n := Sum.inr ⟨0, hn⟩
      have hne : u₀ ≠ v₀ := Sum.inl_ne_inr
      have hle := le_expansion_of_ne (Finite.of_fintype (KmnVertex m n))
        (Metric.semimetricDistPow (kmnDist m n) (p / 2)) dist (kmnEmbedding m n) hne
      have hd_one : Metric.semimetricDistPow (kmnDist m n) (p / 2) u₀ v₀ = 1 := by
        rw [Metric.semimetricDistPow_of_ne_zero (by simp [u₀, v₀]), kmnDist_inl_inr, Real.one_rpow]
      rwa [hd_one, div_one, dist_kmnEmbedding_inl_inr hm hn] at hle
  have hcont : contraction (Metric.semimetricDistPow (kmnDist m n) (p / 2)) dist
      (kmnEmbedding m n) = (2 : ℝ) ^ (p / 2) := by
    refine le_antisymm ?_ ?_
    · refine contraction_le_of_forall hcard fun u v huv ↦ ?_
      cases u with
      | inl i =>
        cases v with
        | inl j =>
          have hij : i ≠ j := fun h ↦ huv (congr_arg Sum.inl h)
          have hd : kmnDist m n (Sum.inl i) (Sum.inl j) = 2 := by simp [kmnDist, hij]
          rw [dist_kmnEmbedding_inl_inl hij,
            Metric.semimetricDistPow_of_ne_zero (by rw [hd]; norm_num), hd, div_one]
        | inr j =>
          rw [dist_kmnEmbedding_inl_inr hm hn i j,
            Metric.semimetricDistPow_of_ne_zero (by simp), kmnDist_inl_inr, Real.one_rpow]
          exact (div_le_iff₀ hsqrtA_pos).mpr hprod_ge_one
      | inr i =>
        cases v with
        | inl j =>
          rw [dist_comm, dist_kmnEmbedding_inl_inr hm hn j i,
            Metric.semimetricDistPow_of_ne_zero (by simp), kmnDist_inr_inl, Real.one_rpow]
          exact (div_le_iff₀ hsqrtA_pos).mpr hprod_ge_one
        | inr j =>
          have hij : i ≠ j := fun h ↦ huv (congr_arg Sum.inr h)
          have hd : kmnDist m n (Sum.inr i) (Sum.inr j) = 2 := by simp [kmnDist, hij]
          rw [dist_kmnEmbedding_inr_inr hij,
            Metric.semimetricDistPow_of_ne_zero (by rw [hd]; norm_num), hd, div_one]
    · by_cases hm2 : 2 ≤ m
      · have hne : (Sum.inl ⟨0, by omega⟩ : KmnVertex m n) ≠ Sum.inl ⟨1, hm2⟩ := by simp
        have hle := le_contraction_of_ne (Finite.of_fintype (KmnVertex m n))
          (Metric.semimetricDistPow (kmnDist m n) (p / 2)) dist (kmnEmbedding m n) hne
        have hd : kmnDist m n (Sum.inl ⟨0, by omega⟩) (Sum.inl ⟨1, hm2⟩) = 2 := by
          simp [kmnDist]
        have hdist : dist (kmnEmbedding m n (Sum.inl ⟨0, by omega⟩))
            (kmnEmbedding m n (Sum.inl ⟨1, hm2⟩)) = 1 :=
          dist_kmnEmbedding_inl_inl (by simp)
        rwa [hdist, div_one, Metric.semimetricDistPow_of_ne_zero (by rw [hd]; norm_num), hd] at hle
      · have hn2 : 2 ≤ n := by omega
        have hne : (Sum.inr ⟨0, by omega⟩ : KmnVertex m n) ≠ Sum.inr ⟨1, hn2⟩ := by simp
        have hle := le_contraction_of_ne (Finite.of_fintype (KmnVertex m n))
          (Metric.semimetricDistPow (kmnDist m n) (p / 2)) dist (kmnEmbedding m n) hne
        have hd : kmnDist m n (Sum.inr ⟨0, by omega⟩) (Sum.inr ⟨1, hn2⟩) = 2 := by
          simp [kmnDist]
        have hdist : dist (kmnEmbedding m n (Sum.inr ⟨0, by omega⟩))
            (kmnEmbedding m n (Sum.inr ⟨1, hn2⟩)) = 1 :=
          dist_kmnEmbedding_inr_inr (by simp)
        rwa [hdist, div_one, Metric.semimetricDistPow_of_ne_zero (by rw [hd]; norm_num), hd] at hle
  rw [hcont, hexp]

/-- **Theorem 4.3 (`Kmn Embedding`, `main.tex:414-423`).** For $K_{m,n}$ with $m, n \ge 1$ and
$m + n \ge 3$:
1. For $p \ge \wp_{m,n}$, $\mathrm{dist}(\phi) = c_2(K_{m,n}, d^{p/2})$.
2. The supremal $p$-negative type is $\wp_{K_{m,n}} = \wp_{m,n}$.
3. For $0 \le p \le \wp_{m,n}$, $c_2(K_{m,n}, d^{p/2}) = 1$.
4. For $p \ge \wp_{m,n}$,
   $c_2(K_{m,n}, d^{p/2}) = 2^{p/2}\bigl(1 - \frac{1}{2}(\frac{1}{m} + \frac{1}{n})\bigr)^{1/2}$. -/
theorem kmn_optimal_embedding {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : 3 ≤ m + n) :
    (∀ p : ℝ, kmnSupremalExponent m n ≤ p →
      Metric.semimetricDistortion (Metric.semimetricDistPow (kmnDist m n) (p / 2)) dist
        (kmnEmbedding m n) =
        Metric.infEuclideanDistortion (Metric.semimetricDistPow (kmnDist m n) (p / 2))) ∧
    Metric.supremalSemimetricPNegativeType (kmnDist m n) =
      ENNReal.ofReal (kmnSupremalExponent m n) ∧
    (∀ p : ℝ, 0 ≤ p → p ≤ kmnSupremalExponent m n →
      (euclideanDistortion (Metric.semimetricDistPow (kmnDist m n) (p / 2))).toReal = 1) ∧
    (∀ p : ℝ, kmnSupremalExponent m n ≤ p →
      (euclideanDistortion (Metric.semimetricDistPow (kmnDist m n) (p / 2))).toReal =
        (2 : ℝ) ^ (p / 2) * Real.sqrt (1 - (1 / (m : ℝ) + 1 / (n : ℝ)) / 2)) := by
  obtain ⟨hA_pos, hwp_pos, h2wp, hprod_one⟩ := kmn_const_bounds hm hn hmn
  set A := 1 - (1 / (m : ℝ) + 1 / (n : ℝ)) / 2
  have hcard : 2 ≤ Fintype.card (KmnVertex m n) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  have hQ_cpsd : (kmnWitnessMatrix m n).IsCenteredPosSemidef :=
    kmnWitnessMatrix_isCenteredPosSemidef hm hn
  have hQ_ne : kmnWitnessMatrix m n ≠ 0 := kmnWitnessMatrix_ne_zero hm hn
  have hQ_pos_sum : 0 < Matrix.posEntrySum (kmnWitnessMatrix m n) :=
    hQ_cpsd.posEntrySum_pos_of_ne_zero hQ_ne
  have heuc_eq_inf : ∀ p : ℝ,
      (euclideanDistortion (Metric.semimetricDistPow (kmnDist m n) (p / 2))).toReal =
        (Metric.infEuclideanDistortion
          (Metric.semimetricDistPow (kmnDist m n) (p / 2))).toReal := by
    intro p
    have hdp := (kmnDist_isSemimetric m n).semimetricDistPow (p / 2)
    have h1 := euclideanDistortion_distPow_sq_eq_max_one_sSup hcard (kmnDist_isSemimetric m n) p
    have h2 := hdp.toReal_infEuclideanDistortion_sq_eq_max_one_sSup hcard
    have hnn1 : 0 ≤ (euclideanDistortion (Metric.semimetricDistPow (kmnDist m n) (p / 2))).toReal :=
      ENNReal.toReal_nonneg
    exact (sq_eq_sq₀ hnn1 ENNReal.toReal_nonneg).mp (h1.trans h2.symm)
  have hge_wp_inf : ∀ p : ℝ, kmnSupremalExponent m n ≤ p →
      (Metric.infEuclideanDistortion (Metric.semimetricDistPow (kmnDist m n) (p / 2))).toReal =
        (2 : ℝ) ^ (p / 2) * Real.sqrt A := by
    intro p hp
    set dp := Metric.semimetricDistPow (kmnDist m n) (p / 2)
    have hdp : Metric.IsSemimetric dp := (kmnDist_isSemimetric m n).semimetricDistPow (p / 2)
    have hmap_toReal : (Metric.semimetricDistortion dp dist (kmnEmbedding m n)).toReal =
        (2 : ℝ) ^ (p / 2) * Real.sqrt A := kmnEmbedding_semimetricDistortion hm hn hmn hp
    have hatt := hasSemimetricDistortion_contraction_mul_expansion hcard hdp
      (Metric.isSemimetric_dist _) (kmnEmbedding_injective hm hn hmn)
    have hnt : Nontrivial (KmnVertex m n) :=
      Fintype.one_lt_card_iff_nontrivial.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hcard)
    have hmap_ne_top : Metric.semimetricDistortion dp dist (kmnEmbedding m n) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (Metric.semimetricDistortion_le_ofReal
          (Metric.HasSemimetricDistortion.one_le hdp hatt) hatt)
    have heuc_le_map : Metric.infEuclideanDistortion dp ≤
        Metric.semimetricDistortion dp dist (kmnEmbedding m n) := by
      refine (Metric.infEuclideanDistortion_le_infFiniteEuclideanDistortion dp
        ((m - 1) + (n - 1))).trans ?_
      rw [Metric.infFiniteEuclideanDistortion_def, Metric.infSemimetricDistortion_def]
      exact iInf_le (fun φ ↦ Metric.semimetricDistortion dp dist φ) (kmnEmbedding m n)
    have hub : (Metric.infEuclideanDistortion dp).toReal ≤ (2 : ℝ) ^ (p / 2) * Real.sqrt A := by
      rw [← hmap_toReal]
      exact ENNReal.toReal_mono hmap_ne_top heuc_le_map
    have hsq_eq := hdp.toReal_infEuclideanDistortion_sq_eq_max_one_sSup hcard
    let Q₁ : Matrix (KmnVertex m n) (KmnVertex m n) ℝ :=
      (Matrix.posEntrySum (kmnWitnessMatrix m n))⁻¹ • kmnWitnessMatrix m n
    have hQ₁_mem : Q₁ ∈ Matrix.centeredPosSemidefUnit (KmnVertex m n) := by
      rw [Matrix.mem_centeredPosSemidefUnit_iff]
      refine ⟨hQ_cpsd.smul (inv_nonneg.mpr hQ_pos_sum.le), ?_⟩
      rw [Matrix.posEntrySum_smul (inv_nonneg.mpr hQ_pos_sum.le),
        inv_mul_cancel₀ hQ_pos_sum.ne']
    have hbdd : BddAbove (Matrix.llrRatio dp '' Matrix.centeredPosSemidefUnit (KmnVertex m n)) :=
      ((Matrix.isCompact_centeredPosSemidefUnit (KmnVertex m n)).image_of_continuousOn
        (Matrix.continuousOn_llrRatio hdp)).bddAbove
    have hratio_le : Matrix.llrRatio dp Q₁ ≤ (Metric.infEuclideanDistortion dp).toReal ^ 2 := by
      rw [hsq_eq]
      exact (le_csSup hbdd ⟨Q₁, hQ₁_mem, rfl⟩).trans (le_max_right _ _)
    have hratio_val : Matrix.llrRatio dp Q₁ = ((2 : ℝ) ^ (p / 2) * Real.sqrt A) ^ 2 := by
      rw [Matrix.llrRatio_smul dp (inv_pos.mpr hQ_pos_sum), llrRatio_kmnWitnessMatrix hm hn p,
        mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (p / 2)) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hA_pos.le]
      have hexp : p / 2 * (2 : ℕ) = p := by push_cast; ring
      rw [hexp]
    rw [hratio_val] at hratio_le
    have hlb : (2 : ℝ) ^ (p / 2) * Real.sqrt A ≤ (Metric.infEuclideanDistortion dp).toReal :=
      (sq_le_sq₀ (by positivity) ENNReal.toReal_nonneg).mp hratio_le
    exact le_antisymm hub hlb
  have hge_wp_eq : ∀ p : ℝ, kmnSupremalExponent m n ≤ p →
      Metric.semimetricDistortion (Metric.semimetricDistPow (kmnDist m n) (p / 2)) dist
        (kmnEmbedding m n) =
        Metric.infEuclideanDistortion (Metric.semimetricDistPow (kmnDist m n) (p / 2)) := by
    intro p hp
    set dp := Metric.semimetricDistPow (kmnDist m n) (p / 2)
    have hdp : Metric.IsSemimetric dp := (kmnDist_isSemimetric m n).semimetricDistPow (p / 2)
    have hatt := hasSemimetricDistortion_contraction_mul_expansion hcard hdp
      (Metric.isSemimetric_dist _) (kmnEmbedding_injective hm hn hmn)
    have hnt : Nontrivial (KmnVertex m n) :=
      Fintype.one_lt_card_iff_nontrivial.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hcard)
    have hmap_ne_top : Metric.semimetricDistortion dp dist (kmnEmbedding m n) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (Metric.semimetricDistortion_le_ofReal
          (Metric.HasSemimetricDistortion.one_le hdp hatt) hatt)
    have heuc_ne_top : Metric.infEuclideanDistortion dp ≠ ⊤ :=
      hdp.infEuclideanDistortion_ne_top_of_finite
    rw [← ENNReal.ofReal_toReal hmap_ne_top, ← ENNReal.ofReal_toReal heuc_ne_top,
      kmnEmbedding_semimetricDistortion hm hn hmn hp, hge_wp_inf p hp]
  have hwp_eq : Metric.supremalSemimetricPNegativeType (kmnDist m n) =
      ENNReal.ofReal (kmnSupremalExponent m n) := by
    refine le_antisymm ?_ ?_
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
      set p := kmnSupremalExponent m n + (ε : ℝ)
      have hp_gt : kmnSupremalExponent m n < p := by linarith
      have hp_pos : 0 < p := hwp_pos.trans hp_gt
      have hnot_neg : ¬ HasPNegativeType (kmnDist m n) p := by
        intro hneg
        have hdist1 := (hasDistortedPNegativeType_one_iff (kmnDist m n) p).mp hneg
        have hquad_le := (hasDistortedPNegativeType_fintype_iff (kmnDist m n) p 1).mp hdist1
          (kmnWitnessMatrix m n) hQ_cpsd
        rw [distortedQuad_kmnWitnessMatrix hm hn p 1, one_pow] at hquad_le
        change 2 * ((2 : ℝ) ^ p * A - 1) ≤ 0 at hquad_le
        have h2p_gt : A⁻¹ < (2 : ℝ) ^ p := by
          rw [← h2wp]
          exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hp_gt
        have hprod_gt : 1 < (2 : ℝ) ^ p * A := (inv_lt_iff_one_lt_mul₀ hA_pos).mp h2p_gt
        linarith
      have hnot_le : ¬ ENNReal.ofReal p ≤ Metric.supremalSemimetricPNegativeType (kmnDist m n) := by
        intro hle
        exact hnot_neg ((hasPNegativeType_iff_isSemimetricPNegativeType (kmnDist m n) p).mpr
          ((Metric.isSemimetricPNegativeType_iff_le_supremal (kmnDist_isSemimetric m n)
            hp_pos.le).mpr hle))
      have hlt_p : Metric.supremalSemimetricPNegativeType (kmnDist m n) ≤ ENNReal.ofReal p :=
        (not_le.mp hnot_le).le
      rwa [ENNReal.ofReal_add hwp_pos.le hε_pos.le, ENNReal.ofReal_coe_nnreal] at hlt_p
    · set wp := kmnSupremalExponent m n
      set dwp := Metric.semimetricDistPow (kmnDist m n) (wp / 2)
      have hdwp : Metric.IsSemimetric dwp := (kmnDist_isSemimetric m n).semimetricDistPow (wp / 2)
      have hsq := hdwp.toReal_infEuclideanDistortion_sq_eq_max_one_sSup hcard
      rw [hge_wp_inf wp le_rfl, hprod_one, one_pow] at hsq
      have hsSup_le : sSup (Matrix.llrRatio dwp ''
          Matrix.centeredPosSemidefUnit (KmnVertex m n)) ≤ 1 :=
        (le_max_right _ _).trans hsq.symm.le
      have hbdd : BddAbove (Matrix.llrRatio dwp ''
          Matrix.centeredPosSemidefUnit (KmnVertex m n)) :=
        ((Matrix.isCompact_centeredPosSemidefUnit (KmnVertex m n)).image_of_continuousOn
          (Matrix.continuousOn_llrRatio hdwp)).bddAbove
      have hdist1 : HasDistortedPNegativeType (kmnDist m n) wp 1 := by
        refine (hasDistortedPNegativeType_fintype_iff (kmnDist m n) wp 1).mpr fun Q hQ ↦ ?_
        by_cases hQ0 : Q = 0
        · simp [hQ0, Metric.distortedQuad_zero]
        · have hpos := hQ.posEntrySum_pos_of_ne_zero hQ0
          let Q₁ := (Matrix.posEntrySum Q)⁻¹ • Q
          have hQ₁_mem : Q₁ ∈ Matrix.centeredPosSemidefUnit (KmnVertex m n) := by
            rw [Matrix.mem_centeredPosSemidefUnit_iff]
            refine ⟨hQ.smul (inv_nonneg.mpr hpos.le), ?_⟩
            rw [Matrix.posEntrySum_smul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
          have hratio_le : Matrix.llrRatio dwp Q ≤ 1 ^ 2 := by
            rw [← Matrix.llrRatio_smul dwp (inv_pos.mpr hpos), one_pow]
            exact (le_csSup hbdd ⟨Q₁, hQ₁_mem, rfl⟩).trans hsSup_le
          have hquad' := (Matrix.llrRatio_le_sq_iff hdwp hQ hQ0 1).mp hratio_le
          convert hquad' using 2
          ext u v
          rw [Metric.semimetricDistPow_div_two_sq wp ((kmnDist_isSemimetric m n).nonneg u v)]
      have hneg : HasPNegativeType (kmnDist m n) wp :=
        (hasDistortedPNegativeType_one_iff (kmnDist m n) wp).mpr hdist1
      exact Metric.le_supremalSemimetricPNegativeType_of
        ((hasPNegativeType_iff_isSemimetricPNegativeType (kmnDist m n) wp).mp hneg)
  have hle_wp_dist : ∀ p : ℝ, 0 ≤ p → p ≤ kmnSupremalExponent m n →
      (euclideanDistortion (Metric.semimetricDistPow (kmnDist m n) (p / 2))).toReal = 1 := by
    intro p hp hp_le
    set dp := Metric.semimetricDistPow (kmnDist m n) (p / 2)
    have hdp : Metric.IsSemimetric dp := (kmnDist_isSemimetric m n).semimetricDistPow (p / 2)
    have hle_sup : ENNReal.ofReal p ≤ Metric.supremalSemimetricPNegativeType (kmnDist m n) := by
      rw [hwp_eq]
      exact ENNReal.ofReal_le_ofReal hp_le
    have hneg : HasPNegativeType (kmnDist m n) p :=
      (hasPNegativeType_iff_isSemimetricPNegativeType (kmnDist m n) p).mpr
        ((Metric.isSemimetricPNegativeType_iff_le_supremal (kmnDist_isSemimetric m n) hp).mpr
          hle_sup)
    have hdist1 : HasDistortedPNegativeType (kmnDist m n) p 1 :=
      (hasDistortedPNegativeType_one_iff (kmnDist m n) p).mp hneg
    have hsSup_le_one : sSup (Matrix.llrRatio dp ''
        Matrix.centeredPosSemidefUnit (KmnVertex m n)) ≤ 1 := by
      refine csSup_le ?_ ?_
      · obtain ⟨Q₀, hQ₀⟩ := Matrix.nonempty_centeredPosSemidefUnit_of_two_le_card hcard
        exact ⟨Matrix.llrRatio dp Q₀, Q₀, hQ₀, rfl⟩
      · rintro r ⟨Q, hQ_mem, rfl⟩
        rw [Matrix.mem_centeredPosSemidefUnit_iff] at hQ_mem
        have hQ_ne : Q ≠ 0 := by
          intro h0
          rw [h0, Matrix.posEntrySum_zero] at hQ_mem
          norm_num at hQ_mem
        have hquad := (hasDistortedPNegativeType_fintype_iff (kmnDist m n) p 1).mp hdist1 Q hQ_mem.1
        have hquad' : Metric.distortedQuad (fun u v : KmnVertex m n ↦ dp u v ^ 2) 1 Q ≤ 0 := by
          convert hquad using 2
          ext u v
          rw [Metric.semimetricDistPow_div_two_sq p ((kmnDist_isSemimetric m n).nonneg u v)]
        simpa only [one_pow] using (Matrix.llrRatio_le_sq_iff hdp hQ_mem.1 hQ_ne 1).mpr hquad'
    have hsq := euclideanDistortion_distPow_sq_eq_max_one_sSup hcard (kmnDist_isSemimetric m n) p
    rw [max_eq_left hsSup_le_one] at hsq
    have hnn : 0 ≤ (euclideanDistortion (Metric.semimetricDistPow (kmnDist m n) (p / 2))).toReal :=
      ENNReal.toReal_nonneg
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith)
  have hge_wp_dist : ∀ p : ℝ, kmnSupremalExponent m n ≤ p →
      (euclideanDistortion (Metric.semimetricDistPow (kmnDist m n) (p / 2))).toReal =
        (2 : ℝ) ^ (p / 2) * Real.sqrt (1 - (1 / (m : ℝ) + 1 / (n : ℝ)) / 2) := fun p hp ↦ by
    rw [heuc_eq_inf p, hge_wp_inf p hp]
  exact ⟨hge_wp_eq, hwp_eq, hle_wp_dist, hge_wp_dist⟩

/-- **Corollary 4.4 (`main.tex:463-467`).** For $K_{m,n}$ with $m, n \ge 1$, $m + n \ge 3$,
$p \ge 0$, and $C \ge 1$, $K_{m,n}$ has $p$-negative type with distortion $C$ if and only if
$p \le \wp_{m,n}$ or $C \ge 2^{p/2}\bigl(1 - \frac{1}{2}(\frac{1}{m} + \frac{1}{n})\bigr)^{1/2}$. -/
theorem kmn_hasDistortedPNegativeType_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : 3 ≤ m + n)
    {p C : ℝ} (hp : 0 ≤ p) (hC : 1 ≤ C) :
    HasDistortedPNegativeType (kmnDist m n) p C ↔
      p ≤ kmnSupremalExponent m n ∨
        (2 : ℝ) ^ (p / 2) * Real.sqrt (1 - (1 / (m : ℝ) + 1 / (n : ℝ)) / 2) ≤ C := by
  obtain ⟨_, _, hle_wp_dist, hge_wp_dist⟩ := kmn_optimal_embedding hm hn hmn
  set dp := Metric.semimetricDistPow (kmnDist m n) (p / 2)
  have hdp : Metric.IsSemimetric dp := (kmnDist_isSemimetric m n).semimetricDistPow (p / 2)
  have hcard : 2 ≤ Fintype.card (KmnVertex m n) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  have htfae := finite_distorted_embedding_tfae (kmnDist_isSemimetric m n) hp hC
  have h_emb_iff : HasDistortedPNegativeType (kmnDist m n) p C ↔
      ∃ Φ : KmnVertex m n → EuclideanSpace ℝ (Fin (Fintype.card (KmnVertex m n))),
        HasDistortionAtMost dp dist C Φ :=
    htfae.out 1 2
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨Φ, hΦ⟩ := h_emb_iff.mp h
    by_cases hp_le : p ≤ kmnSupremalExponent m n
    · exact Or.inl hp_le
    · refine Or.inr ?_
      rw [← hge_wp_dist p (le_of_not_ge hp_le)]
      have hquad := (linial_london_rabinovich_finite hdp hC).mp ⟨Φ, hΦ⟩
      have hsq := euclideanDistortion_distPow_sq_eq_max_one_sSup hcard (kmnDist_isSemimetric m n) p
      have hsSup_le : sSup (Matrix.llrRatio dp ''
          Matrix.centeredPosSemidefUnit (KmnVertex m n)) ≤ C ^ 2 := by
        refine csSup_le ?_ ?_
        · obtain ⟨Q₀, hQ₀⟩ := Matrix.nonempty_centeredPosSemidefUnit_of_two_le_card hcard
          exact ⟨Matrix.llrRatio dp Q₀, Q₀, hQ₀, rfl⟩
        · rintro r ⟨Q, hQ_mem, rfl⟩
          rw [Matrix.mem_centeredPosSemidefUnit_iff] at hQ_mem
          have hQ_ne : Q ≠ 0 := by
            intro h0
            rw [h0, Matrix.posEntrySum_zero] at hQ_mem
            norm_num at hQ_mem
          exact (Matrix.llrRatio_le_sq_iff hdp hQ_mem.1 hQ_ne C).mpr (hquad Q hQ_mem.1)
      have hsq_le : (euclideanDistortion dp).toReal ^ 2 ≤ C ^ 2 := by
        rw [hsq]
        exact max_le (one_le_pow₀ hC) hsSup_le
      exact (sq_le_sq₀ ENNReal.toReal_nonneg (zero_le_one.trans hC)).mp hsq_le
  · have htoReal_le : (euclideanDistortion dp).toReal ≤ C := by
      rcases h with hp_le | hC_ge
      · rw [hle_wp_dist p hp hp_le]
        exact hC
      · by_cases hp_le : p ≤ kmnSupremalExponent m n
        · rw [hle_wp_dist p hp hp_le]
          exact hC
        · rw [hge_wp_dist p (le_of_not_ge hp_le)]
          exact hC_ge
    have hsq := euclideanDistortion_distPow_sq_eq_max_one_sSup hcard (kmnDist_isSemimetric m n) p
    have hsSup_le : sSup (Matrix.llrRatio dp ''
        Matrix.centeredPosSemidefUnit (KmnVertex m n)) ≤ C ^ 2 := by
      have hmax_le : max 1 (sSup (Matrix.llrRatio dp ''
          Matrix.centeredPosSemidefUnit (KmnVertex m n))) ≤ C ^ 2 := by
        rw [← hsq]
        exact pow_le_pow_left₀ ENNReal.toReal_nonneg htoReal_le 2
      exact (le_max_right _ _).trans hmax_le
    have hbdd : BddAbove (Matrix.llrRatio dp '' Matrix.centeredPosSemidefUnit (KmnVertex m n)) :=
      ((Matrix.isCompact_centeredPosSemidefUnit (KmnVertex m n)).image_of_continuousOn
        (Matrix.continuousOn_llrRatio hdp)).bddAbove
    have hquad : ∀ Q : Matrix (KmnVertex m n) (KmnVertex m n) ℝ, Q.IsCenteredPosSemidef →
        Metric.distortedQuad (fun u v ↦ dp u v ^ 2) C Q ≤ 0 := by
      intro Q hQ
      by_cases hQ0 : Q = 0
      · simp [hQ0, Metric.distortedQuad_zero]
      · have hpos := hQ.posEntrySum_pos_of_ne_zero hQ0
        let Q₁ := (Matrix.posEntrySum Q)⁻¹ • Q
        have hQ₁_mem : Q₁ ∈ Matrix.centeredPosSemidefUnit (KmnVertex m n) := by
          rw [Matrix.mem_centeredPosSemidefUnit_iff]
          refine ⟨hQ.smul (inv_nonneg.mpr hpos.le), ?_⟩
          rw [Matrix.posEntrySum_smul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
        have hratio_le : Matrix.llrRatio dp Q ≤ C ^ 2 := by
          rw [← Matrix.llrRatio_smul dp (inv_pos.mpr hpos)]
          exact (le_csSup hbdd ⟨Q₁, hQ₁_mem, rfl⟩).trans hsSup_le
        exact (Matrix.llrRatio_le_sq_iff hdp hQ hQ0 C).mp hratio_le
    exact h_emb_iff.mpr ((linial_london_rabinovich_finite hdp hC).mpr hquad)

/-- **Corollary 4.5 (`main.tex:472-476`).** For $K_{m,n}$ with $m, n \ge 1$, $m + n \ge 3$,
$p \ge 0$, and $C \ge 1$, $K_{m,n}$ has strict $p$-negative type with distortion $C$ if and only if
$p < \wp_{m,n}$ or $C > 2^{p/2}\bigl(1 - \frac{1}{2}(\frac{1}{m} + \frac{1}{n})\bigr)^{1/2}$. -/
theorem kmn_hasStrictDistortedPNegativeType_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : 3 ≤ m + n) {p C : ℝ} (hp : 0 ≤ p) (hC : 1 ≤ C) :
    HasStrictDistortedPNegativeType (kmnDist m n) p C ↔
      p < kmnSupremalExponent m n ∨
        (2 : ℝ) ^ (p / 2) * Real.sqrt (1 - (1 / (m : ℝ) + 1 / (n : ℝ)) / 2) < C := by
  obtain ⟨hA_pos, hwp_pos, h2wp, _⟩ := kmn_const_bounds hm hn hmn
  set A := 1 - (1 / (m : ℝ) + 1 / (n : ℝ)) / 2
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_cases hp_lt : p < kmnSupremalExponent m n
    · exact Or.inl hp_lt
    · refine Or.inr ?_
      have hquad := (hasStrictDistortedPNegativeType_fintype_iff (kmnDist m n) p C).mp h
        (kmnWitnessMatrix m n) (kmnWitnessMatrix_isCenteredPosSemidef hm hn)
        (kmnWitnessMatrix_ne_zero hm hn)
      rw [distortedQuad_kmnWitnessMatrix hm hn p C] at hquad
      change 2 * ((2 : ℝ) ^ p * A - C ^ 2) < 0 at hquad
      have hsq_lt : ((2 : ℝ) ^ (p / 2) * Real.sqrt A) ^ 2 < C ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (p / 2)) 2,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hA_pos.le]
        have hexp : p / 2 * (2 : ℕ) = p := by push_cast; ring
        rw [hexp]
        linarith
      exact (sq_lt_sq₀ (by positivity) (zero_le_one.trans hC)).mp hsq_lt
  · have h_of_lt_wp : p < kmnSupremalExponent m n →
        HasStrictDistortedPNegativeType (kmnDist m n) p C := by
      intro hp_lt
      by_cases hp_zero : p = 0
      · subst hp_zero
        have hwp_neg : HasPNegativeType (kmnDist m n) (kmnSupremalExponent m n) :=
          (hasDistortedPNegativeType_one_iff (kmnDist m n) (kmnSupremalExponent m n)).mpr
            ((kmn_hasDistortedPNegativeType_iff hm hn hmn hwp_pos.le le_rfl).mpr (Or.inl le_rfl))
        have h0_strict : HasStrictPNegativeType (kmnDist m n) 0 :=
          basic_negative_type_strict_of_lt (kmnDist_isSemimetric m n) le_rfl hwp_pos hwp_neg
        have h0_dist1 : HasStrictDistortedPNegativeType (kmnDist m n) 0 1 :=
          (hasStrictDistortedPNegativeType_one_iff (kmnDist m n) 0).mp h0_strict
        refine (hasStrictDistortedPNegativeType_fintype_iff (kmnDist m n) 0 C).mpr
          fun Q hQ hQ_ne ↦ ?_
        have hlt1 := (hasStrictDistortedPNegativeType_fintype_iff (kmnDist m n) 0 1).mp h0_dist1
          Q hQ hQ_ne
        exact (Metric.distortedQuad_mono
          (fun u v ↦ ((kmnDist_isSemimetric m n).semimetricDistPow 0).nonneg u v)
          zero_le_one hC Q).trans_lt hlt1
      · have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp_zero)
        have hwp_dist1 : HasDistortedPNegativeType (kmnDist m n) (kmnSupremalExponent m n) 1 :=
          (kmn_hasDistortedPNegativeType_iff hm hn hmn hwp_pos.le le_rfl).mpr (Or.inl le_rfl)
        have hp_strict1 : HasStrictDistortedPNegativeType (kmnDist m n) p 1 := by
          simpa only [Real.one_rpow] using
            hwp_dist1.strict_of_lt_exponent (kmnDist_isSemimetric m n) hp_pos hp_lt le_rfl
        rcases eq_or_lt_of_le hC with rfl | hC_gt_one
        · exact hp_strict1
        · have hp_dist1 : HasDistortedPNegativeType (kmnDist m n) p 1 :=
            (kmn_hasDistortedPNegativeType_iff hm hn hmn hp le_rfl).mpr (Or.inl hp_lt.le)
          exact hp_dist1.strict_of_lt_distortion (kmnDist_isSemimetric m n) hp_pos le_rfl hC_gt_one
    rcases h with hp_lt | hC_gt
    · exact h_of_lt_wp hp_lt
    · by_cases hp_lt : p < kmnSupremalExponent m n
      · exact h_of_lt_wp hp_lt
      · have hp_ge : kmnSupremalExponent m n ≤ p := le_of_not_gt hp_lt
        have hp_pos : 0 < p := hwp_pos.trans_le hp_ge
        have h2p_ge : A⁻¹ ≤ (2 : ℝ) ^ p := by
          rw [← h2wp]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp_ge
        have hval_ge_one : 1 ≤ (2 : ℝ) ^ (p / 2) * Real.sqrt A := by
          refine (sq_le_sq₀ zero_le_one (by positivity)).mp ?_
          rw [one_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (p / 2)) 2,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hA_pos.le]
          have hexp : p / 2 * (2 : ℕ) = p := by push_cast; ring
          rw [hexp]
          exact (inv_le_iff_one_le_mul₀ hA_pos).mp h2p_ge
        have hC_gt_one : 1 < C := hval_ge_one.trans_lt hC_gt
        let C₁ : ℝ := max 1 ((2 : ℝ) ^ (p / 2) * Real.sqrt A)
        have hC₁_ge : 1 ≤ C₁ := le_max_left 1 _
        have hC₁_lt : C₁ < C := max_lt_iff.mpr ⟨hC_gt_one, hC_gt⟩
        have hdist_C₁ : HasDistortedPNegativeType (kmnDist m n) p C₁ :=
          (kmn_hasDistortedPNegativeType_iff hm hn hmn hp hC₁_ge).mpr (Or.inr (le_max_right 1 _))
        exact hdist_C₁.strict_of_lt_distortion (kmnDist_isSemimetric m n) hp_pos hC₁_ge hC₁_lt

end BipartiteGraph

section Theorem16Counterexample

/-- **Counterexample to the literal formula in Theorem 1.6 and Corollary 2.5
(`main.tex:117-121, 203-207`).** On any two-point metric space $(\mathrm{Fin}\, 2, \mathrm{dist})$,
we have $|\mathrm{Fin}\, 2| \ge 2$ and $c_2(\mathrm{Fin}\, 2, \mathrm{dist})^2 = 1$, whereas every
nonzero $Q \in \mathcal{O}_2(\mathbb{R})$ has positive entries only on the diagonal (where
$\mathrm{dist}(i, i) = 0$), so $\rho_{\mathrm{dist}}(Q) = 0$ and the unadjusted supremum over
nonzero $Q \in \mathcal{O}_2(\mathbb{R})$ equals $0 \neq 1$. -/
theorem theorem_1_6_counterexample (m : MetricSpace (Fin 2)) :
    let _ : MetricSpace (Fin 2) := m
    2 ≤ Fintype.card (Fin 2) ∧
    Metric.IsSemimetric (dist : Fin 2 → Fin 2 → ℝ) ∧
    (euclideanDistortion (dist : Fin 2 → Fin 2 → ℝ)).toReal ^ 2 = 1 ∧
    (∀ Q : Matrix (Fin 2) (Fin 2) ℝ, Q.IsCenteredPosSemidef → Q ≠ 0 →
      Matrix.llrRatio (dist : Fin 2 → Fin 2 → ℝ) Q = 0) ∧
    sSup (Matrix.llrRatio (dist : Fin 2 → Fin 2 → ℝ) ''
      {Q : Matrix (Fin 2) (Fin 2) ℝ | Q.IsCenteredPosSemidef ∧ Q ≠ 0}) = 0 := by
  let _ : MetricSpace (Fin 2) := m
  have hcard : 2 ≤ Fintype.card (Fin 2) := by simp
  have hd : Metric.IsSemimetric (dist : Fin 2 → Fin 2 → ℝ) := Metric.isSemimetric_dist (Fin 2)
  have hratio : ∀ Q : Matrix (Fin 2) (Fin 2) ℝ, Q.IsCenteredPosSemidef → Q ≠ 0 →
      Matrix.llrRatio (dist : Fin 2 → Fin 2 → ℝ) Q = 0 := by
    intro Q hQ _
    rw [Matrix.llrRatio_def]
    have hnum : (∑ i : Fin 2, ∑ j : Fin 2,
        if 0 < Q i j then (dist i j : ℝ) ^ 2 * Q i j else 0) = 0 := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      have h00 : Q 0 0 + Q 0 1 = 0 := by simpa [Fin.sum_univ_two] using hQ.row_sum 0
      have h10 : Q 1 0 + Q 1 1 = 0 := by simpa [Fin.sum_univ_two] using hQ.row_sum 1
      have hd0 : 0 ≤ Q 0 0 := hQ.diag_nonneg 0
      have hd1 : 0 ≤ Q 1 1 := hQ.diag_nonneg 1
      have hnot01 : ¬ 0 < Q 0 1 := by linarith
      have hnot10 : ¬ 0 < Q 1 0 := by linarith
      simp [hnot01, hnot10]
    rw [hnum, zero_div]
  have hsSup_zero : sSup (Matrix.llrRatio (dist : Fin 2 → Fin 2 → ℝ) ''
      {Q : Matrix (Fin 2) (Fin 2) ℝ | Q.IsCenteredPosSemidef ∧ Q ≠ 0}) = 0 := by
    let Q₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else -1
    have hQ₀_cpsd : Q₀.IsCenteredPosSemidef := by
      have heq : Q₀ = Matrix.of fun i j : Fin 2 ↦
          (if i = 0 then (1 : ℝ) else -1) * (if j = 0 then 1 else -1) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Q₀]
      rw [heq]
      exact Matrix.IsCenteredPosSemidef.of_vecMulVec (by simp [Fin.sum_univ_two])
    have hQ₀_ne : Q₀ ≠ 0 := by
      intro h0
      have := congr_fun (congr_fun h0 0) 0
      simp [Q₀] at this
    have hset_eq : (Matrix.llrRatio (dist : Fin 2 → Fin 2 → ℝ) ''
        {Q : Matrix (Fin 2) (Fin 2) ℝ | Q.IsCenteredPosSemidef ∧ Q ≠ 0}) = {0} := by
      ext r
      simp only [Set.mem_image, Set.mem_singleton_iff]
      refine ⟨?_, fun hr ↦ ⟨Q₀, ⟨hQ₀_cpsd, hQ₀_ne⟩, hratio Q₀ hQ₀_cpsd hQ₀_ne ▸ hr.symm⟩⟩
      rintro ⟨Q, ⟨hQ, hQ_ne⟩, rfl⟩
      exact hratio Q hQ hQ_ne
    rw [hset_eq, csSup_singleton]
  have hdist_sq : (euclideanDistortion (dist : Fin 2 → Fin 2 → ℝ)).toReal ^ 2 = 1 := by
    rw [euclideanDistortion_sq_eq_max_one_sSup hcard hd]
    have hsub : (Matrix.llrRatio (dist : Fin 2 → Fin 2 → ℝ) ''
        Matrix.centeredPosSemidefUnit (Fin 2)) = {0} := by
      let Q₁ : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of fun i j ↦ if i = j then (1 / 2 : ℝ) else -(1 / 2)
      have hQ₁_cpsd : Q₁.IsCenteredPosSemidef := by
        have heq : Q₁ = Matrix.of fun i j : Fin 2 ↦
            (if i = 0 then (1 / Real.sqrt 2 : ℝ) else -(1 / Real.sqrt 2)) *
              (if j = 0 then (1 / Real.sqrt 2 : ℝ) else -(1 / Real.sqrt 2)) := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [Q₁, one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        rw [heq]
        exact Matrix.IsCenteredPosSemidef.of_vecMulVec (by simp [Fin.sum_univ_two])
      have hQ₁_unit : Q₁ ∈ Matrix.centeredPosSemidefUnit (Fin 2) := by
        rw [Matrix.mem_centeredPosSemidefUnit_iff]
        refine ⟨hQ₁_cpsd, ?_⟩
        rw [Matrix.posEntrySum_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [Q₁]
        norm_num
      ext r
      simp only [Set.mem_image, Set.mem_singleton_iff]
      refine ⟨?_, fun hr ↦ ⟨Q₁, hQ₁_unit, ?_⟩⟩
      · rintro ⟨Q, hQ_mem, rfl⟩
        rw [Matrix.mem_centeredPosSemidefUnit_iff] at hQ_mem
        have hQ_ne : Q ≠ 0 := by
          intro h0
          rw [h0, Matrix.posEntrySum_zero] at hQ_mem
          norm_num at hQ_mem
        exact hratio Q hQ_mem.1 hQ_ne
      · rw [Matrix.mem_centeredPosSemidefUnit_iff] at hQ₁_unit
        have hQ₁_ne : Q₁ ≠ 0 := by
          intro h0
          rw [h0, Matrix.posEntrySum_zero] at hQ₁_unit
          norm_num at hQ₁_unit
        exact (hratio Q₁ hQ₁_unit.1 hQ₁_ne).trans hr.symm
    rw [hsub, csSup_singleton]
    norm_num
  exact ⟨hcard, hd, hdist_sq, hratio, hsSup_zero⟩

end Theorem16Counterexample

end Papers.arxiv_2309_16070

end
