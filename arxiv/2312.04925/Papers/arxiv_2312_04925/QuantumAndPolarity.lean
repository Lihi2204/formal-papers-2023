module
/- Source paper attribution (adapted work):
   Adapted in Lean 4 from Matthew Kwan and Yuval Wigderson, https://arxiv.org/abs/2312.04925v3
   (v3, (c) 2024 authors, CC BY 4.0 https://creativecommons.org/licenses/by/4.0/), without
   warranties; no author endorsement implied (see README.md). -/
public import PaperLib.Combinatorics.ExtremalGraphTheory.FourCycleExtremal
public import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
public import PaperLib.Combinatorics.SpectralGraph.QuantumIndependence

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Quantum Inertia Separation and Polarity Non-Square Graphs

This module formalizes two key ingredients for the main applications of the inertia-bound paper
(`main.tex`):

1. **Quantum/Frankl–Rödl inertia separation (`thm:quantum`)**:
   `SimpleGraph.exists_quantum_inertia_separation` combines the Frankl–Rödl independence bound
   for Boolean orthogonality graphs `orthogonalityGraph (2 ^ k)` with the Walsh–Hadamard lower
   bound on `quantumIndepNum` and the Wocjan–Elphick–Abiad Hermitian inertia bound.
2. **Polarity non-square graph (`polarityNonSquareGraph p`) for `thm:intro main`**:
   For primes `p ≡ 3 (mod 4)`, `SimpleGraph.polarityNonSquareGraph p` is the induced subgraph of
   `erdosRenyiPolarityGraph p` on points of $\mathrm{PG}(2, \mathbb{F}_p)$ whose self-dot product
   is a non-square in $\mathbb{F}_p$. We prove its vertex count `p * (p + 1) / 2`, regularity of
   degree `(p - 1) / 2`, girth at least `5`, least adjacency eigenvalue bound `-√p ≤ μ`, and the
   quantum Hoffman ratio bound `α(G) ≤ α_q(G) ≤ |λ_min / (λ_max - λ_min)| * n ≤ 4 * n ^ (3 / 4)`.

## Main declarations

* `SimpleGraph.exists_quantum_inertia_separation`: existence of `C, c, ε > 0` and arbitrarily
  large `n` with `α(G) ≤ C * n ^ (1 - ε)` and `c * (n / log n) ≤ α_q(G) ≤ n_{≥ 0}(A)`.
* `SimpleGraph.polarityNonSquareVertex`, `SimpleGraph.polarityNonSquareGraph`,
  `SimpleGraph.polarityNonSquareGraph_def`, `SimpleGraph.polarityNonSquareGraph_adj`:
  induced subgraph of `erdosRenyiPolarityGraph p` on non-square vertices.
* `SimpleGraph.card_polarityNonSquareVertex`: `|V| = p * (p + 1) / 2` for prime `p ≡ 3 (mod 4)`.
* `SimpleGraph.isRegularOfDegree_polarityNonSquareGraph`: `((p - 1) / 2)`-regularity.
* `SimpleGraph.five_le_egirth_polarityNonSquareGraph`: `(5 : ℕ∞) ≤ egirth`.
* `SimpleGraph.neg_sqrt_le_eigenvalues_polarityNonSquareGraph`: `-Real.sqrt p ≤ eigenvalues₀ i`.
* `SimpleGraph.polarityNonSquareGraph_ratio_bound`: quantum and classical ratio bound
  `≤ 4 n ^ (3 / 4)`.

## Source correspondence

From `main.tex`:

- `\label{thm:quantum}`: `SimpleGraph.exists_quantum_inertia_separation`.
- `\label{thm:intro main}` (graph construction, regularity, girth, spectrum, and ratio bound):
  `SimpleGraph.polarityNonSquareVertex`, `SimpleGraph.polarityNonSquareGraph`,
  `SimpleGraph.card_polarityNonSquareVertex`,
  `SimpleGraph.isRegularOfDegree_polarityNonSquareGraph`,
  `SimpleGraph.five_le_egirth_polarityNonSquareGraph`,
  `SimpleGraph.neg_sqrt_le_eigenvalues_polarityNonSquareGraph`,
  `SimpleGraph.polarityNonSquareGraph_ratio_bound`.
-/

@[expose] public section

open scoped Finset Matrix

namespace Papers.arxiv_2312_04925

namespace SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Quantum Independence vs. Classical Independence Separation (`thm:quantum`) -/

section QuantumSeparation

private lemma iso_indepNum_eq {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    G₁.indepNum = G₂.indepNum := by
  classical
  apply le_antisymm
  · obtain ⟨s, hs⟩ := G₁.exists_isNIndepSet_indepNum
    have hmap : G₂.IsIndepSet ((s.map e.toEquiv.toEmbedding : Finset V₂) : Set V₂) := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp (by simpa using hx) with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp (by simpa using hy) with ⟨b, hb, rfl⟩
      intro hadj
      exact hs.isIndepSet ha hb (fun h ↦ hxy (congrArg e h)) (e.map_adj_iff.mp hadj)
    simpa [hs.card_eq] using hmap.card_le_indepNum
  · obtain ⟨s, hs⟩ := G₂.exists_isNIndepSet_indepNum
    have hmap : G₁.IsIndepSet ((s.map e.symm.toEquiv.toEmbedding : Finset V₁) : Set V₁) := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp (by simpa using hx) with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp (by simpa using hy) with ⟨b, hb, rfl⟩
      intro hadj
      exact hs.isIndepSet ha hb (fun h ↦ hxy (congrArg e.symm h)) (e.symm.map_adj_iff.mp hadj)
    simpa [hs.card_eq] using hmap.card_le_indepNum

private lemma iso_quantumIndepNum_le {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    G₁.quantumIndepNum ≤ G₂.quantumIndepNum := by
  rw [quantumIndepNum_def, quantumIndepNum_def]
  by_cases hne : {m : ℕ | ∃ d P, G₁.IsQuantumIndepSet d m P}.Nonempty
  · refine csSup_le hne fun m ⟨d, P, hP⟩ ↦ le_csSup G₂.bddAbove_isQuantumIndepSet ⟨d, ?_, ?_⟩
    · exact fun i v ↦ P i (e.symm v)
    · rw [isQuantumIndepSet_iff] at hP ⊢
      rcases hP with ⟨hd, hproj, hsum, hdisj⟩
      refine ⟨hd, fun i v ↦ hproj i (e.symm v), fun i ↦ ?_, fun i j u v hij huv ↦ ?_⟩
      · simpa using (Equiv.sum_comp e.symm.toEquiv (fun x ↦ P i x)).trans (hsum i)
      · refine hdisj i j (e.symm u) (e.symm v) hij ?_
        rcases huv with rfl | hadj
        · exact Or.inl rfl
        · exact Or.inr (e.symm.map_adj_iff.mpr hadj)
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

private lemma iso_quantumIndepNum_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    G₁.quantumIndepNum = G₂.quantumIndepNum :=
  le_antisymm (iso_quantumIndepNum_le e) (iso_quantumIndepNum_le e.symm)

/-- **Quantum inertia separation (`thm:quantum`)**: there exist absolute constants `C, c, ε > 0`
such that for infinitely many `n` there is an `n`-vertex graph `G` with `α(G) ≤ C n^(1 - ε)` and
`c (n / log n) ≤ α_q(G) ≤ n_{≥ 0}(A)` for every Hermitian weighted adjacency matrix `A` of `G`. -/
theorem exists_quantum_inertia_separation :
    ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
      ∀ N : ℕ, ∃ n ≥ N, ∃ G : SimpleGraph (Fin n),
        (G.indepNum : ℝ) ≤ C * (n : ℝ) ^ (1 - ε) ∧
        c * ((n : ℝ) / Real.log n) ≤ (G.quantumIndepNum : ℝ) ∧
        ∀ (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian),
          A ∈ G.hermitianWeightedAdjSet → (G.quantumIndepNum : ℝ) ≤ hA.nonnegInertia := by
  obtain ⟨ε₀, hε₀_pos, hε₀_lt, hfr⟩ := exists_pos_indepNum_orthogonalityGraph_le
  have h2sub_pos : 0 < 2 - ε₀ := by linarith
  have h2sub_lt : 2 - ε₀ < 2 := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let ε : ℝ := 1 - Real.log (2 - ε₀) / Real.log 2
  have hε_pos : 0 < ε := by
    dsimp [ε]
    have hlog_lt : Real.log (2 - ε₀) < Real.log 2 := Real.log_lt_log h2sub_pos h2sub_lt
    linarith [(div_lt_one hlog2_pos).mpr hlog_lt]
  refine ⟨1, Real.log 2, ε, zero_lt_one, hlog2_pos, hε_pos, fun N ↦ ?_⟩
  let k : ℕ := max 2 N
  have hk2 : 2 ≤ k := le_max_left 2 N
  have hkN : N ≤ k := le_max_right 2 N
  let m : ℕ := 2 ^ k
  have hm_pos : 0 < m := Nat.two_pow_pos k
  have hm_div4 : 4 ∣ m := ⟨2 ^ (k - 2), by
    dsimp [m]; rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, Nat.add_sub_of_le hk2]⟩
  let n : ℕ := 2 ^ m
  have hn_ge_N : N ≤ n := by
    have hk_lt_m : k < m := Nat.lt_two_pow_self
    have hm_lt_n : m < n := Nat.lt_two_pow_self
    omega
  let G₀ := orthogonalityGraph m
  have hcardV : Fintype.card (Fin m → Bool) = Fintype.card (Fin n) := by
    simp [n, Fintype.card_fin, Fintype.card_bool]
  let e : (Fin m → Bool) ≃ Fin n := Fintype.equivOfCardEq hcardV
  let G : SimpleGraph (Fin n) := G₀.map e.toEmbedding
  have he_iso : G₀ ≃g G := Iso.map e G₀
  refine ⟨n, hn_ge_N, G, ?_, ?_, fun A hA hmem ↦ ?_⟩
  · rw [one_mul, ← iso_indepNum_eq he_iso]
    have hind₀ : (G₀.indepNum : ℝ) ≤ (2 - ε₀) ^ m := hfr m hm_pos hm_div4
    have hrpow : (n : ℝ) ^ (1 - ε) = (2 - ε₀) ^ m := by
      have h1ε : 1 - ε = Real.log (2 - ε₀) / Real.log 2 := by dsimp [ε]; ring
      have hn_eq : (n : ℝ) = (2 : ℝ) ^ m := by simp [n]
      rw [h1ε, hn_eq, Real.rpow_def_of_pos (by positivity)]
      rw [Real.log_pow, mul_assoc, mul_div_cancel₀ _ hlog2_pos.ne', ← Real.log_pow,
        Real.exp_log (pow_pos h2sub_pos m)]
    exact hrpow ▸ hind₀
  · have hq_eq : G₀.quantumIndepNum = G.quantumIndepNum := iso_quantumIndepNum_eq he_iso
    have hwh : 2 ^ m / m ≤ G.quantumIndepNum := by
      rw [← hq_eq]; exact two_pow_div_le_quantumIndepNum_orthogonalityGraph k
    have hk_le_m : k ≤ m := Nat.le_of_lt Nat.lt_two_pow_self
    have hm_dvd_n : m ∣ n := Nat.pow_dvd_pow 2 hk_le_m
    have hdiv_cast : ((2 ^ m / m : ℕ) : ℝ) = (n : ℝ) / (m : ℝ) := by
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      rw [eq_div_iff hm_ne]
      exact_mod_cast Nat.div_mul_cancel hm_dvd_n
    have hlogn : Real.log (n : ℝ) = (m : ℝ) * Real.log 2 := by
      have hn_eq : (n : ℝ) = (2 : ℝ) ^ m := by simp [n]
      rw [hn_eq, Real.log_pow]
    have hrhs : Real.log 2 * ((n : ℝ) / Real.log (n : ℝ)) = (n : ℝ) / (m : ℝ) := by
      rw [hlogn]
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      field_simp [hlog2_pos.ne', hm_ne]
    rw [hrhs, ← hdiv_cast]
    exact_mod_cast hwh
  · exact_mod_cast G.quantumIndepNum_le_nonnegInertia hA hmem

end QuantumSeparation

/-! ### 2. Polarity Non-Square Graph `polarityNonSquareGraph` -/

section PolarityNonSquare

/-- Decidability of the non-square predicate on $\mathrm{PG}(2, \mathbb{F}_p)$. -/
instance instDecidablePolarityNonSquarePred (p : ℕ) [NeZero p] :
    DecidablePred (fun u : Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p) ↦
      ¬ IsSquare (projDot (projCoord u) (projCoord u))) := fun u ↦
  let inst : Decidable (IsSquare (projDot (projCoord u) (projCoord u))) :=
    decidable_of_iff (∃ y : ZMod p, y * y = projDot (projCoord u) (projCoord u))
      ⟨fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩, fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩⟩
  @instDecidableNot _ inst

/-- The vertex type of the non-square induced subgraph of `erdosRenyiPolarityGraph p`:
projective points `u` in $\mathrm{PG}(2, \mathbb{F}_p)$ whose self-dot product is a non-square. -/
abbrev polarityNonSquareVertex (p : ℕ) : Type :=
  {u : Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p) // ¬ IsSquare (projDot (projCoord u) (projCoord u))}

/-- The induced subgraph of `erdosRenyiPolarityGraph p` on `polarityNonSquareVertex p`. -/
def polarityNonSquareGraph (p : ℕ) : SimpleGraph (polarityNonSquareVertex p) :=
  (erdosRenyiPolarityGraph p).comap Subtype.val

/-- Definitional expansion of `SimpleGraph.polarityNonSquareGraph`. -/
theorem polarityNonSquareGraph_def (p : ℕ) :
    polarityNonSquareGraph p = (erdosRenyiPolarityGraph p).comap Subtype.val :=
  rfl

/-- Adjacency characterization in `SimpleGraph.polarityNonSquareGraph`. -/
@[simp, grind =]
theorem polarityNonSquareGraph_adj {p : ℕ} {u v : polarityNonSquareVertex p} :
    (polarityNonSquareGraph p).Adj u v ↔
      u ≠ v ∧ projDot (projCoord u.1) (projCoord v.1) = 0 := by
  rw [polarityNonSquareGraph_def, comap_adj, erdosRenyiPolarityGraph_adj, ne_eq, ne_eq,
    Subtype.coe_inj]

/-- Decidable adjacency instance for `SimpleGraph.polarityNonSquareGraph`. -/
instance instDecidableRelPolarityNonSquareGraphAdj (p : ℕ) :
    DecidableRel (polarityNonSquareGraph p).Adj := fun u v ↦ by
  rw [polarityNonSquareGraph_adj]; infer_instance

/-! #### Quadratic Arithmetic over `ZMod p` for `p ≡ 3 (mod 4)` -/

private lemma projDot_def' {p : ℕ} (a b : ZMod p × ZMod p × ZMod p) :
    projDot a b = a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2 := rfl

private lemma projCoord_inl {p : ℕ} (x : Unit) :
    projCoord (.inl x : Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p)) = (0, 0, 1) := rfl

private lemma projCoord_inr_inl {p : ℕ} (x : ZMod p) :
    projCoord (.inr (.inl x) : Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p)) = (0, 1, x) := rfl

private lemma projCoord_inr_inr {p : ℕ} (x y : ZMod p) :
    projCoord (.inr (.inr (x, y)) : Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p)) = (1, x, y) := rfl

private lemma projDot_symm {p : ℕ} (a b : ZMod p × ZMod p × ZMod p) :
    projDot a b = projDot b a := by
  simp only [projDot_def', mul_comm]

private lemma not_isSquare_neg_one (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    ¬ IsSquare (-1 : ZMod p) := by
  rw [ZMod.exists_sq_eq_neg_one_iff]; simp [hp4]

private lemma one_add_sq_ne_zero (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) (x : ZMod p) :
    1 + x ^ 2 ≠ 0 := by
  intro h
  exact not_isSquare_neg_one p hp4 ⟨x, by linear_combination -h⟩

private lemma ringChar_zmod_ne_two (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; omega

private lemma two_ne_zero_zmod (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    (2 : ZMod p) ≠ 0 := by
  intro h2
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  omega

private lemma isSquare_mul_of_not_isSquare {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) : IsSquare (a * b) ∧ a * b ≠ 0 := by
  have hχa : quadraticChar (ZMod p) a = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr ha
  have hχb : quadraticChar (ZMod p) b = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hb
  have hχab : quadraticChar (ZMod p) (a * b) = 1 := by
    rw [map_mul, hχa, hχb]; norm_num
  have hab0 : a * b ≠ 0 := fun h0 ↦ by simp [h0] at hχab
  exact ⟨(quadraticChar_one_iff_isSquare hab0).mp hχab, hab0⟩

private lemma not_isSquare_mul_of_isSquare {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (ha : IsSquare a) (ha0 : a ≠ 0) (hb : ¬ IsSquare b) : ¬ IsSquare (a * b) := by
  have hχa : quadraticChar (ZMod p) a = 1 := (quadraticChar_one_iff_isSquare ha0).mpr ha
  have hχb : quadraticChar (ZMod p) b = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hb
  rw [← quadraticChar_neg_one_iff_not_isSquare, map_mul, hχa, hχb]; norm_num

private lemma projDot_nonSquare_ne_zero {p : ℕ} {u : polarityNonSquareVertex p} :
    projDot (projCoord u.1) (projCoord u.1) ≠ 0 :=
  fun h0 ↦ u.2 (h0 ▸ IsSquare.zero)

/-! #### Vertex Count `|V(polarityNonSquareGraph p)| = p * (p + 1) / 2` -/

private lemma sum_quadraticChar_sq_add_eq_neg_one (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3)
    {c : ZMod p} (hc : c ≠ 0) :
    ∑ y : ZMod p, quadraticChar (ZMod p) (y ^ 2 + c) = -1 := by
  have hF : ringChar (ZMod p) ≠ 2 := ringChar_zmod_ne_two p hp4
  have hfib : ∑ y : ZMod p, quadraticChar (ZMod p) (y ^ 2 + c) =
      ∑ z : ZMod p, (quadraticChar (ZMod p) z + 1) * quadraticChar (ZMod p) (z + c) := by
    have h1 := Finset.sum_fiberwise (Finset.univ : Finset (ZMod p)) (fun y : ZMod p ↦ y ^ 2)
      (fun y : ZMod p ↦ quadraticChar (ZMod p) (y ^ 2 + c))
    rw [← h1]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hcon : ∑ x ∈ Finset.univ.filter (fun y : ZMod p ↦ y ^ 2 = z),
        quadraticChar (ZMod p) (x ^ 2 + c) =
        ∑ _x ∈ Finset.univ.filter (fun y : ZMod p ↦ y ^ 2 = z),
          quadraticChar (ZMod p) (z + c) :=
      Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
    rw [hcon, Finset.sum_const, nsmul_eq_mul]
    have hcard : (#(Finset.univ.filter fun y : ZMod p ↦ y ^ 2 = z) : ℤ) =
        quadraticChar (ZMod p) z + 1 := by
      have hcs := quadraticChar_card_sqrts hF z
      simpa [Set.toFinset_ofPred] using hcs
    rw [hcard]
  rw [hfib]
  have hexp : ∀ z : ZMod p,
      (quadraticChar (ZMod p) z + 1) * quadraticChar (ZMod p) (z + c) =
        quadraticChar (ZMod p) z * quadraticChar (ZMod p) (z + c) +
          quadraticChar (ZMod p) (z + c) := fun z ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib]
  have hlin : ∑ z : ZMod p, quadraticChar (ZMod p) (z + c) = 0 := by
    have hcomp := Equiv.sum_comp (Equiv.addRight c) (fun w : ZMod p ↦ quadraticChar (ZMod p) w)
    simpa [Equiv.addRight] using hcomp.trans (quadraticChar_sum_zero hF)
  rw [hlin, add_zero]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
  simp only [MulChar.map_zero, zero_mul, zero_add]
  have hterm : ∀ z ∈ (Finset.univ : Finset (ZMod p)).erase 0,
      quadraticChar (ZMod p) z * quadraticChar (ZMod p) (z + c) =
        quadraticChar (ZMod p) (1 + c * z⁻¹) := fun z hz ↦ by
    have hz0 : z ≠ 0 := (Finset.mem_erase.mp hz).1
    have hsq1 : quadraticChar (ZMod p) (z ^ 2) = 1 :=
      (quadraticChar_one_iff_isSquare (pow_ne_zero 2 hz0)).mpr ⟨z, by ring⟩
    calc quadraticChar (ZMod p) z * quadraticChar (ZMod p) (z + c)
        = quadraticChar (ZMod p) (z * (z + c)) := (map_mul _ _ _).symm
      _ = quadraticChar (ZMod p) (z ^ 2 * (1 + c * z⁻¹)) := by
          congr 1; field_simp [hz0]
      _ = quadraticChar (ZMod p) (z ^ 2) * quadraticChar (ZMod p) (1 + c * z⁻¹) := map_mul _ _ _
      _ = quadraticChar (ZMod p) (1 + c * z⁻¹) := by rw [hsq1, one_mul]
  rw [Finset.sum_congr rfl hterm]
  have hbij : ∑ z ∈ (Finset.univ : Finset (ZMod p)).erase 0,
      quadraticChar (ZMod p) (1 + c * z⁻¹) =
      ∑ w ∈ (Finset.univ : Finset (ZMod p)).erase 1, quadraticChar (ZMod p) w := by
    refine Finset.sum_bij (fun z _ ↦ 1 + c * z⁻¹) (fun z hz ↦ ?_) (fun z₁ _ z₂ _ heq ↦ ?_)
      (fun w hw ↦ ?_) (fun _ _ ↦ rfl)
    · have hz0 : z ≠ 0 := (Finset.mem_erase.mp hz).1
      exact Finset.mem_erase.mpr
        ⟨fun h1 ↦ mul_ne_zero hc (inv_ne_zero hz0) (by linear_combination h1), Finset.mem_univ _⟩
    · have hc_inv : c⁻¹ * (1 + c * z₁⁻¹ - 1) = c⁻¹ * (1 + c * z₂⁻¹ - 1) := by rw [heq]
      have hinv : z₁⁻¹ = z₂⁻¹ := by simpa [hc] using hc_inv
      exact inv_injective hinv
    · have hw1 : w - 1 ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hw).1
      refine ⟨c * (w - 1)⁻¹, Finset.mem_erase.mpr ⟨mul_ne_zero hc (inv_ne_zero hw1),
        Finset.mem_univ _⟩, ?_⟩
      field_simp [hc, hw1]; ring
  rw [hbij]
  have hsum := Finset.add_sum_erase (Finset.univ : Finset (ZMod p))
    (fun w : ZMod p ↦ quadraticChar (ZMod p) w) (Finset.mem_univ (1 : ZMod p))
  rw [quadraticChar_sum_zero hF] at hsum
  have h1 : quadraticChar (ZMod p) 1 = 1 := map_one _
  linarith

/-- The non-square vertex set `polarityNonSquareVertex p` has cardinality `p * (p + 1) / 2`
for every prime `p ≡ 3 (mod 4)`. -/
theorem card_polarityNonSquareVertex (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    Fintype.card (polarityNonSquareVertex p) = p * (p + 1) / 2 := by
  classical
  let q : Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p) → ZMod p :=
    fun u ↦ projDot (projCoord u) (projCoord u)
  let N₀ := #(Finset.univ.filter fun u ↦ q u = 0)
  let N₁ := #(Finset.univ.filter fun u ↦ q u ≠ 0 ∧ IsSquare (q u))
  let N₂ := #(Finset.univ.filter fun u ↦ ¬ IsSquare (q u))
  have hcard_V0 : Fintype.card (Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p)) = p ^ 2 + p + 1 := by
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, ZMod.card]; ring
  have hpart : N₀ + N₁ + N₂ = p ^ 2 + p + 1 := by
    have hsplit : ∀ u : Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p),
        (if q u = 0 then (1 : ℕ) else 0) +
          (if q u ≠ 0 ∧ IsSquare (q u) then 1 else 0) +
          (if ¬ IsSquare (q u) then 1 else 0) = 1 := fun u ↦ by
      by_cases h0 : q u = 0
      · simp [h0, IsSquare.zero]
      · by_cases hs : IsSquare (q u) <;> simp [h0, hs]
    have hsum := Finset.sum_congr rfl fun u (_ : u ∈ Finset.univ) ↦ hsplit u
    simp only [Finset.sum_add_distrib, Finset.sum_boole] at hsum
    simpa [N₀, N₁, N₂, hcard_V0] using hsum
  have hχ_sum : ∑ u : Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p), quadraticChar (ZMod p) (q u) =
      -(p : ℤ) := by
    rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have h0 : quadraticChar (ZMod p) (q (.inl ())) = 1 := by
      simp [q, projDot_def', projCoord_inl]
    have h1 : ∑ x : ZMod p, quadraticChar (ZMod p) (q (.inr (.inl x))) = -1 := by
      have hq1 : ∀ x : ZMod p, q (.inr (.inl x)) = x ^ 2 + 1 := fun x ↦ by
        simp [q, projDot_def', projCoord_inr_inl]; ring
      simp_rw [hq1]
      exact sum_quadraticChar_sq_add_eq_neg_one p hp4 one_ne_zero
    have h2 : ∑ x : ZMod p, ∑ y : ZMod p, quadraticChar (ZMod p) (q (.inr (.inr (x, y)))) =
        -(p : ℤ) := by
      have hq2 : ∀ x y : ZMod p, q (.inr (.inr (x, y))) = y ^ 2 + (1 + x ^ 2) := fun x y ↦ by
        simp [q, projDot_def', projCoord_inr_inr]; ring
      simp_rw [hq2]
      have hrow : ∀ x : ZMod p,
          ∑ y : ZMod p, quadraticChar (ZMod p) (y ^ 2 + (1 + x ^ 2)) = -1 := fun x ↦
        sum_quadraticChar_sq_add_eq_neg_one p hp4 (one_add_sq_ne_zero p hp4 x)
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_neg_one]
    rw [h0, h1, h2]; ring
  have hχ_counts : (N₁ : ℤ) - (N₂ : ℤ) = -(p : ℤ) := by
    have hval : ∀ u : Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p),
        quadraticChar (ZMod p) (q u) =
          (if q u ≠ 0 ∧ IsSquare (q u) then (1 : ℤ) else 0) -
            (if ¬ IsSquare (q u) then 1 else 0) := fun u ↦ by
      by_cases h0 : q u = 0
      · simp [h0, IsSquare.zero]
      · by_cases hs : IsSquare (q u)
        · simp [h0, hs, (quadraticChar_one_iff_isSquare h0).mpr hs]
        · simp [h0, hs, quadraticChar_neg_one_iff_not_isSquare.mpr hs]
    have hsum : ∑ u : Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p), quadraticChar (ZMod p) (q u) =
        (N₁ : ℤ) - (N₂ : ℤ) := by
      simp_rw [hval, Finset.sum_sub_distrib, Finset.sum_boole]
      norm_cast
    linarith
  have hN0 : N₀ = p + 1 := by
    have hF : ringChar (ZMod p) ≠ 2 := ringChar_zmod_ne_two p hp4
    have hχneg1 : quadraticChar (ZMod p) (-1) = -1 :=
      quadraticChar_neg_one_iff_not_isSquare.mpr (not_isSquare_neg_one p hp4)
    have hsum0 : (N₀ : ℤ) = (p : ℤ) + 1 := by
      have hbool : (N₀ : ℤ) = ∑ u : Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p),
          if q u = 0 then (1 : ℤ) else 0 := by
        simp [N₀, Finset.sum_boole]
      rw [hbool, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type,
        Fintype.sum_prod_type]
      have h0 : (if q (.inl ()) = 0 then (1 : ℤ) else 0) = 0 := by
        simp [q, projDot_def', projCoord_inl]
      have h1 : (∑ x : ZMod p, if q (.inr (.inl x)) = 0 then (1 : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          have hne : q (.inr (.inl x)) ≠ 0 := by
            simpa [q, projDot_def', projCoord_inr_inl, sq] using one_add_sq_ne_zero p hp4 x
          simp [hne]
      have h2 : (∑ x : ZMod p, ∑ y : ZMod p,
          if q (.inr (.inr (x, y))) = 0 then (1 : ℤ) else 0) = (p : ℤ) + 1 := by
        have hrow : ∀ x : ZMod p,
            (∑ y : ZMod p, if q (.inr (.inr (x, y))) = 0 then (1 : ℤ) else 0) =
              1 - quadraticChar (ZMod p) (1 + x ^ 2) := fun x ↦ by
          have hcs := quadraticChar_card_sqrts hF (-(1 + x ^ 2))
          have heq : Finset.univ.filter (fun y : ZMod p ↦ q (.inr (.inr (x, y))) = 0) =
              {y : ZMod p | y ^ 2 = -(1 + x ^ 2)}.toFinset := by
            ext y
            rw [Finset.mem_filter, Set.mem_toFinset]
            exact ⟨fun ⟨_, h⟩ ↦ by
                dsimp only [q] at h; rw [projDot_def', projCoord_inr_inr] at h
                change y ^ 2 = -(1 + x ^ 2)
                linear_combination h,
              fun h ↦ ⟨Finset.mem_univ _, by
                change y ^ 2 = -(1 + x ^ 2) at h
                dsimp only [q]; rw [projDot_def', projCoord_inr_inr]
                linear_combination h⟩⟩
          have hcard : (∑ y : ZMod p, if q (.inr (.inr (x, y))) = 0 then (1 : ℤ) else 0) =
              (#(Finset.univ.filter fun y : ZMod p ↦ q (.inr (.inr (x, y))) = 0) : ℤ) := by
            simp [Finset.sum_boole]
          rw [hcard, heq]
          have hχneg : quadraticChar (ZMod p) (-(1 + x ^ 2)) =
              -quadraticChar (ZMod p) (1 + x ^ 2) := by
            rw [neg_eq_neg_one_mul, map_mul, hχneg1]; ring
          rw [hχneg] at hcs
          simpa [Set.toFinset_ofPred] using (by linarith : (#{y : ZMod p | y ^ 2 =
            -(1 + x ^ 2)}.toFinset : ℤ) = 1 - quadraticChar (ZMod p) (1 + x ^ 2))
        simp_rw [hrow, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
          nsmul_eq_mul, mul_one]
        have hsq1 : ∑ x : ZMod p, quadraticChar (ZMod p) (1 + x ^ 2) = -1 := by
          simp_rw [add_comm (1 : ZMod p)]
          exact sum_quadraticChar_sq_add_eq_neg_one p hp4 one_ne_zero
        linarith
      rw [h0, h1, h2]; ring
    exact_mod_cast hsum0
  have hN2_eq : 2 * N₂ = p * (p + 1) := by
    have h2 : 2 * (N₂ : ℤ) = (p : ℤ) * ((p : ℤ) + 1) := by
      have hp1 : (N₀ : ℤ) + (N₁ : ℤ) + (N₂ : ℤ) = (p : ℤ) ^ 2 + (p : ℤ) + 1 := by
        exact_mod_cast hpart
      have hp0 : (N₀ : ℤ) = (p : ℤ) + 1 := by exact_mod_cast hN0
      linarith
    exact_mod_cast h2
  have hcard_eq : Fintype.card (polarityNonSquareVertex p) = N₂ := by
    change Fintype.card {u : Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p) // ¬ IsSquare (q u)} = N₂
    exact Fintype.card_subtype _
  rw [hcard_eq, ← hN2_eq, Nat.mul_div_right _ (by decide)]

/-- The non-square vertex set `polarityNonSquareVertex p` is nonempty for prime `p ≡ 3 (mod 4)`. -/
theorem card_polarityNonSquareVertex_pos (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    0 < Fintype.card (polarityNonSquareVertex p) := by
  have hp3 : 3 ≤ p := by
    have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
    omega
  rw [card_polarityNonSquareVertex p hp4]
  have h2dvd : 2 ∣ p * (p + 1) := by
    rcases Nat.even_or_odd p with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact dvd_mul_of_dvd_left ⟨m, by omega⟩ _
    · exact dvd_mul_of_dvd_right ⟨m + 1, by omega⟩ _
  exact Nat.div_pos (Nat.le_of_lt (by nlinarith)) (by decide)

/-! #### Regularity of Degree `(p - 1) / 2` -/

private lemma card_units_nonSquare (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    #(Finset.univ.filter fun s : (ZMod p)ˣ ↦ ¬ IsSquare (s : ZMod p)) = (p - 1) / 2 := by
  classical
  let sqSet := Finset.univ.filter fun s : (ZMod p)ˣ ↦ IsSquare (s : ZMod p)
  have hsq_eq : sqSet = Finset.univ.image (fun t : (ZMod p)ˣ ↦ t * t) := by
    ext s
    simp only [sqSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨r, hr⟩
      have hr0 : r ≠ 0 := fun h0 ↦ s.ne_zero (by rw [hr, h0, mul_zero])
      exact ⟨Units.mk0 r hr0, Units.ext hr.symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t, rfl⟩
  have h2to1 : 2 * sqSet.card = Fintype.card (ZMod p)ˣ := by
    rw [hsq_eq]
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun t : (ZMod p)ˣ ↦ t * t) (s := (Finset.univ : Finset (ZMod p)ˣ))
      (t := Finset.univ.image (fun t : (ZMod p)ˣ ↦ t * t))
      (fun t _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ t))
    have htwo : ∀ s ∈ Finset.univ.image (fun t : (ZMod p)ˣ ↦ t * t),
        #(Finset.univ.filter fun t : (ZMod p)ˣ ↦ t * t = s) = 2 := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨t, -, rfl⟩
      have hfilt : Finset.univ.filter (fun u : (ZMod p)ˣ ↦ u * u = t * t) = {t, -t} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Units.ext_iff, Units.val_mul, Units.val_neg]
        simpa [sq] using sq_eq_sq_iff_eq_or_eq_neg
      rw [hfilt, Finset.card_pair]
      intro ht
      have h2t : (2 : ZMod p) * (t : ZMod p) = 0 := by
        have := congrArg Units.val ht
        simp only [Units.val_neg] at this
        linear_combination this
      exact (mul_ne_zero (two_ne_zero_zmod p hp4) t.ne_zero) h2t
    rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, Finset.card_univ] at hfib
    linarith
  have htot : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod p)ˣ))
    (p := fun s : (ZMod p)ˣ ↦ IsSquare (s : ZMod p))
  rw [htot] at h2to1
  rw [Finset.card_univ, htot] at hpart
  change sqSet.card + #(Finset.univ.filter fun s : (ZMod p)ˣ ↦ ¬ IsSquare (s : ZMod p)) =
    p - 1 at hpart
  omega

private lemma projCoord_eq_of_smul_vec {p : ℕ} [Fact p.Prime]
    {v : ZMod p × ZMod p × ZMod p} (hv : v ≠ (0, 0, 0)) :
    ∃ (y : Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p)) (c : ZMod p),
      c ≠ 0 ∧ v = (c * (projCoord y).1, c * (projCoord y).2.1, c * (projCoord y).2.2) := by
  by_cases hv0 : v.1 ≠ 0
  · refine ⟨.inr (.inr (v.2.1 / v.1, v.2.2 / v.1)), v.1, hv0, ?_⟩
    ext <;> simp [projCoord_inr_inr, mul_div_cancel₀ _ hv0]
  · push Not at hv0
    by_cases hv1 : v.2.1 ≠ 0
    · refine ⟨.inr (.inl (v.2.2 / v.2.1)), v.2.1, hv1, ?_⟩
      ext <;> simp [projCoord_inr_inl, hv0, mul_div_cancel₀ _ hv1]
    · push Not at hv1
      have hv2 : v.2.2 ≠ 0 := fun h ↦ hv (Prod.ext hv0 (Prod.ext hv1 h))
      refine ⟨.inl (), v.2.2, hv2, ?_⟩
      ext <;> simp [projCoord_inl, hv0, hv1]

private lemma projCoord_mem_polarityNonSquareVertex_of_smul {p : ℕ} [Fact p.Prime]
    {y : Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p)} {v : ZMod p × ZMod p × ZMod p} {c : ZMod p}
    (hc : c ≠ 0)
    (hv : v = (c * (projCoord y).1, c * (projCoord y).2.1, c * (projCoord y).2.2)) :
    (¬ IsSquare (projDot v v) ↔ ¬ IsSquare (projDot (projCoord y) (projCoord y))) ∧
      projDot v v = c ^ 2 * projDot (projCoord y) (projCoord y) := by
  have hq : projDot v v = c ^ 2 * projDot (projCoord y) (projCoord y) := by
    rw [hv, projDot_def', projDot_def']; ring
  refine ⟨?_, hq⟩
  rw [hq]
  constructor <;> intro hnsq hsq
  · refine hnsq ?_
    rcases hsq with ⟨r, hr⟩
    refine ⟨c * r, ?_⟩
    calc c ^ 2 * projDot (projCoord y) (projCoord y) = c ^ 2 * (r * r) := by rw [hr]
      _ = (c * r) * (c * r) := by ring
  · refine hnsq ?_
    rcases hsq with ⟨r, hr⟩
    refine ⟨r * c⁻¹, ?_⟩
    calc projDot (projCoord y) (projCoord y) =
          (c ^ 2)⁻¹ * (c ^ 2 * projDot (projCoord y) (projCoord y)) := by field_simp [hc]
      _ = (c ^ 2)⁻¹ * (r * r) := by rw [hr]
      _ = (r * c⁻¹) * (r * c⁻¹) := by field_simp [hc]

private lemma card_units_mul_nonSquare (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3)
    {x : ZMod p} (hx : x ≠ 0) :
    #(Finset.univ.filter fun s : (ZMod p)ˣ ↦ ¬ IsSquare (x * (s : ZMod p))) = (p - 1) / 2 := by
  classical
  let xu := Units.mk0 x hx
  have hbij : #(Finset.univ.filter fun s : (ZMod p)ˣ ↦ ¬ IsSquare (x * (s : ZMod p))) =
      #(Finset.univ.filter fun t : (ZMod p)ˣ ↦ ¬ IsSquare (t : ZMod p)) := by
    refine Finset.card_bij (fun s _ ↦ xu * s) (fun s hs ↦ ?_)
      (fun s₁ _ s₂ _ h ↦ mul_left_cancel h) (fun t ht ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Units.val_mul] at hs ⊢
      exact hs
    · refine ⟨xu⁻¹ * t, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Units.val_mul,
        Units.val_inv_eq_inv_val] at ht ⊢
      change ¬ IsSquare (x * (x⁻¹ * (t : ZMod p)))
      rwa [← mul_assoc, mul_inv_cancel₀ hx, one_mul]
  rw [hbij, card_units_nonSquare p hp4]

private lemma proj_gram3 {p : ℕ} (a b c : ZMod p × ZMod p × ZMod p)
    (hab : projDot a b = 0) (hac : projDot a c = 0) (hbc : projDot b c = 0) :
    let B : Matrix (Fin 3) (Fin 3) (ZMod p) :=
      ![![a.1, a.2.1, a.2.2], ![b.1, b.2.1, b.2.2], ![c.1, c.2.1, c.2.2]]
    B * Bᵀ = Matrix.diagonal ![projDot a a, projDot b b, projDot c c] := by
  intro B; ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j
  · change a.1 * a.1 + a.2.1 * a.2.1 + a.2.2 * a.2.2 = projDot a a; rfl
  · change a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2 = 0; exact hab
  · change a.1 * c.1 + a.2.1 * c.2.1 + a.2.2 * c.2.2 = 0; exact hac
  · change b.1 * a.1 + b.2.1 * a.2.1 + b.2.2 * a.2.2 = 0; rw [projDot_symm] at hab; exact hab
  · change b.1 * b.1 + b.2.1 * b.2.1 + b.2.2 * b.2.2 = projDot b b; rfl
  · change b.1 * c.1 + b.2.1 * c.2.1 + b.2.2 * c.2.2 = 0; exact hbc
  · change c.1 * a.1 + c.2.1 * a.2.1 + c.2.2 * a.2.2 = 0; rw [projDot_symm] at hac; exact hac
  · change c.1 * b.1 + c.2.1 * b.2.1 + c.2.2 * b.2.2 = 0; rw [projDot_symm] at hbc; exact hbc
  · change c.1 * c.1 + c.2.1 * c.2.1 + c.2.2 * c.2.2 = projDot c c; rfl

/-- Every vertex of `polarityNonSquareGraph p` has degree `(p - 1) / 2` when
`p ≡ 3 (mod 4)` is prime. -/
theorem isRegularOfDegree_polarityNonSquareGraph (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    (polarityNonSquareGraph p).IsRegularOfDegree ((p - 1) / 2) := by
  intro u
  rw [← card_neighborFinset_eq_degree]
  let a := projCoord u.1
  have ha_nsq : ¬ IsSquare (projDot a a) := u.2
  have ha_ne0 : projDot a a ≠ 0 := projDot_nonSquare_ne_zero
  obtain ⟨⟨r, hr⟩, hr2_ne0⟩ := isSquare_mul_of_not_isSquare (not_isSquare_neg_one p hp4) ha_nsq
  have hr_ne0 : r ≠ 0 := fun h0 ↦ hr2_ne0 (by rw [hr, h0, mul_zero])
  have ha_sq : projDot a a = -(r ^ 2) := by linear_combination -hr
  have hw0_ex : ∃ w₀ : ZMod p × ZMod p × ZMod p,
      projDot a w₀ = 0 ∧ projDot w₀ w₀ ≠ 0 := by
    rcases hu1 : u.1 with ⟨⟩ | x | ⟨x, y⟩
    · exfalso; apply ha_nsq; refine ⟨1, ?_⟩
      simp [a, hu1, projCoord_inl, projDot_def']
    · refine ⟨(1, 0, 0), ?_, ?_⟩
      · simp [a, hu1, projCoord_inr_inl, projDot_def']
      · simp [projDot_def']
    · refine ⟨(-x, 1, 0), ?_, ?_⟩
      · simp [a, hu1, projCoord_inr_inr, projDot_def']
      · simpa [projDot_def', sq, add_comm] using one_add_sq_ne_zero p hp4 x
  obtain ⟨w₀, haw₀, hw₀_ne0⟩ := hw0_ex
  let w₁ : ZMod p × ZMod p × ZMod p :=
    (a.2.1 * w₀.2.2 - a.2.2 * w₀.2.1,
     a.2.2 * w₀.1 - a.1 * w₀.2.2,
     a.1 * w₀.2.1 - a.2.1 * w₀.1)
  have haw₁ : projDot a w₁ = 0 := by dsimp only [w₁]; rw [projDot_def']; ring
  have hw₀₁ : projDot w₀ w₁ = 0 := by dsimp only [w₁]; rw [projDot_def']; ring
  have hw₁_sq : projDot w₁ w₁ = projDot a a * projDot w₀ w₀ := by
    have h : projDot w₁ w₁ = projDot a a * projDot w₀ w₀ - (projDot a w₀) ^ 2 := by
      dsimp only [w₁]; rw [projDot_def', projDot_def', projDot_def', projDot_def']; ring
    rw [h, haw₀]; ring
  have hw₁_ne0 : projDot w₁ w₁ ≠ 0 := by rw [hw₁_sq]; exact mul_ne_zero ha_ne0 hw₀_ne0
  have hlin_indep : ∀ α β : ZMod p,
      (α * w₀.1 + β * w₁.1, α * w₀.2.1 + β * w₁.2.1, α * w₀.2.2 + β * w₁.2.2) = (0, 0, 0) →
        α = 0 ∧ β = 0 := fun α β h0 ↦ by
    have hdot0 : projDot w₀ (α * w₀.1 + β * w₁.1, α * w₀.2.1 + β * w₁.2.1,
        α * w₀.2.2 + β * w₁.2.2) = 0 := by rw [h0]; simp [projDot_def']
    have hdot1 : projDot w₁ (α * w₀.1 + β * w₁.1, α * w₀.2.1 + β * w₁.2.1,
        α * w₀.2.2 + β * w₁.2.2) = 0 := by rw [h0]; simp [projDot_def']
    have hα : α * projDot w₀ w₀ = 0 := by
      calc α * projDot w₀ w₀ = α * projDot w₀ w₀ + β * projDot w₀ w₁ := by
            rw [hw₀₁, mul_zero, add_zero]
        _ = projDot w₀ (α * w₀.1 + β * w₁.1, α * w₀.2.1 + β * w₁.2.1,
              α * w₀.2.2 + β * w₁.2.2) := by
            rw [projDot_def', projDot_def', projDot_def']; ring
        _ = 0 := hdot0
    have hβ : β * projDot w₁ w₁ = 0 := by
      calc β * projDot w₁ w₁ = α * projDot w₀ w₁ + β * projDot w₁ w₁ := by
            rw [hw₀₁, mul_zero, zero_add]
        _ = projDot w₁ (α * w₀.1 + β * w₁.1, α * w₀.2.1 + β * w₁.2.1,
              α * w₀.2.2 + β * w₁.2.2) := by
            rw [projDot_def', projDot_def', projDot_def']; ring
        _ = 0 := hdot1
    exact ⟨(mul_eq_zero.mp hα).resolve_right hw₀_ne0, (mul_eq_zero.mp hβ).resolve_right hw₁_ne0⟩
  let vecOf : (ZMod p)ˣ → ZMod p × ZMod p × ZMod p := fun s ↦
    let α := r * (1 + (s : ZMod p))
    let β := 1 - (s : ZMod p)
    (α * w₀.1 + β * w₁.1, α * w₀.2.1 + β * w₁.2.1, α * w₀.2.2 + β * w₁.2.2)
  have hvec_ne0 : ∀ s : (ZMod p)ˣ, vecOf s ≠ (0, 0, 0) := fun s h0 ↦ by
    obtain ⟨hα, hβ⟩ := hlin_indep _ _ h0
    have hs1 : (s : ZMod p) = 1 := (sub_eq_zero.mp hβ).symm
    have h2r : (2 : ZMod p) * r = 0 := by linear_combination hα - r * hs1
    exact (mul_ne_zero (two_ne_zero_zmod p hp4) hr_ne0) h2r
  have hvec_orth : ∀ s : (ZMod p)ˣ, projDot a (vecOf s) = 0 := fun s ↦ by
    have h : projDot a (vecOf s) =
        r * (1 + (s : ZMod p)) * projDot a w₀ + (1 - (s : ZMod p)) * projDot a w₁ := by
      dsimp only [vecOf]; rw [projDot_def', projDot_def', projDot_def']; ring
    rw [h, haw₀, haw₁, mul_zero, mul_zero, add_zero]
  have hvec_q : ∀ s : (ZMod p)ˣ,
      projDot (vecOf s) (vecOf s) = (2 * r) ^ 2 * projDot w₀ w₀ * (s : ZMod p) := fun s ↦ by
    have h : projDot (vecOf s) (vecOf s) =
        (r * (1 + (s : ZMod p))) ^ 2 * projDot w₀ w₀ +
        2 * (r * (1 + (s : ZMod p))) * (1 - (s : ZMod p)) * projDot w₀ w₁ +
        (1 - (s : ZMod p)) ^ 2 * projDot w₁ w₁ := by
      dsimp only [vecOf]; rw [projDot_def', projDot_def', projDot_def', projDot_def']; ring
    rw [h, hw₀₁, hw₁_sq, ha_sq]
    ring
  let ptOf (s : (ZMod p)ˣ) : Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p) :=
    (projCoord_eq_of_smul_vec (hvec_ne0 s)).choose
  have hptOf_spec (s : (ZMod p)ˣ) : ∃ c : ZMod p, c ≠ 0 ∧
      vecOf s = (c * (projCoord (ptOf s)).1, c * (projCoord (ptOf s)).2.1,
        c * (projCoord (ptOf s)).2.2) :=
    (projCoord_eq_of_smul_vec (hvec_ne0 s)).choose_spec
  let instDec : DecidablePred (fun s : (ZMod p)ˣ ↦ ¬ IsSquare (projDot w₀ w₀ * (s : ZMod p))) :=
    Classical.decPred _
  let S := @Finset.filter (ZMod p)ˣ (fun s ↦ ¬ IsSquare (projDot w₀ w₀ * (s : ZMod p)))
    instDec Finset.univ
  have hS_card : S.card = (p - 1) / 2 := by
    convert card_units_mul_nonSquare p hp4 hw₀_ne0
  rw [← hS_card]
  have hnsq_of : ∀ s ∈ S, ¬ IsSquare (projDot (projCoord (ptOf s)) (projCoord (ptOf s))) := by
    intro s hs
    rcases hptOf_spec s with ⟨c, hc, hvec⟩
    rw [← (projCoord_mem_polarityNonSquareVertex_of_smul hc hvec).1, hvec_q s]
    have h2r : (2 * r) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (two_ne_zero_zmod p hp4) hr_ne0)
    have hmem : ¬ IsSquare (projDot w₀ w₀ * (s : ZMod p)) := (Finset.mem_filter.mp hs).2
    rw [mul_assoc]
    exact not_isSquare_mul_of_isSquare ⟨2 * r, by ring⟩ h2r hmem
  refine (Finset.card_bij (fun s hs ↦ (⟨ptOf s, hnsq_of s hs⟩ : polarityNonSquareVertex p))
    (fun s hs ↦ ?_) (fun s₁ _ s₂ _ heq ↦ ?_) (fun v hv ↦ ?_)).symm
  · rw [mem_neighborFinset, polarityNonSquareGraph_adj]
    rcases hptOf_spec s with ⟨c, hc, hvec⟩
    have horth : projDot a (projCoord (ptOf s)) = 0 := by
      have hmul : c * projDot a (projCoord (ptOf s)) = projDot a (vecOf s) := by
        rw [hvec, projDot_def', projDot_def']; ring
      rw [hvec_orth s] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left hc
    refine ⟨?_, horth⟩
    intro hsu
    have heq0 : projDot a (projCoord (ptOf s)) = projDot a a := by
      have : ptOf s = u.1 := congrArg Subtype.val hsu.symm
      rw [this]
    rw [horth] at heq0
    exact ha_ne0 heq0.symm
  · have hpt_eq : ptOf s₁ = ptOf s₂ := congrArg Subtype.val heq
    rcases hptOf_spec s₁ with ⟨c₁, hc₁, hvec₁⟩
    rcases hptOf_spec s₂ with ⟨c₂, hc₂, hvec₂⟩
    have hv_smul : vecOf s₁ = ((c₁ / c₂) * (vecOf s₂).1, (c₁ / c₂) * (vecOf s₂).2.1,
        (c₁ / c₂) * (vecOf s₂).2.2) := by
      rw [hvec₁, hvec₂, hpt_eq]
      ext <;> simp <;> field_simp [hc₂]
    let d := c₁ / c₂
    have hdiff : ((r * (1 + (s₁ : ZMod p)) - d * (r * (1 + (s₂ : ZMod p)))) * w₀.1 +
        ((1 - (s₁ : ZMod p)) - d * (1 - (s₂ : ZMod p))) * w₁.1,
        (r * (1 + (s₁ : ZMod p)) - d * (r * (1 + (s₂ : ZMod p)))) * w₀.2.1 +
        ((1 - (s₁ : ZMod p)) - d * (1 - (s₂ : ZMod p))) * w₁.2.1,
        (r * (1 + (s₁ : ZMod p)) - d * (r * (1 + (s₂ : ZMod p)))) * w₀.2.2 +
        ((1 - (s₁ : ZMod p)) - d * (1 - (s₂ : ZMod p))) * w₁.2.2) = (0, 0, 0) := by
      have h1 := congrArg Prod.fst hv_smul
      have h2 := congrArg (Prod.fst ∘ Prod.snd) hv_smul
      have h3 := congrArg (Prod.snd ∘ Prod.snd) hv_smul
      dsimp only [vecOf, Function.comp_apply] at h1 h2 h3
      ext <;> dsimp only [d]
      · linear_combination h1
      · linear_combination h2
      · linear_combination h3
    obtain ⟨hα, hβ⟩ := hlin_indep _ _ hdiff
    have hcross : r * ((1 + (s₁ : ZMod p)) * (1 - (s₂ : ZMod p)) -
        (1 + (s₂ : ZMod p)) * (1 - (s₁ : ZMod p))) = 0 := by
      linear_combination (1 - (s₂ : ZMod p)) * hα - (r * (1 + (s₂ : ZMod p))) * hβ
    have h2s : (2 : ZMod p) * ((s₁ : ZMod p) - (s₂ : ZMod p)) = 0 := by
      have h' := (mul_eq_zero.mp hcross).resolve_left hr_ne0
      linear_combination h'
    exact Units.ext (sub_eq_zero.mp ((mul_eq_zero.mp h2s).resolve_left (two_ne_zero_zmod p hp4)))
  · rw [mem_neighborFinset, polarityNonSquareGraph_adj] at hv
    let b := projCoord v.1
    have hbv_ne0 : projDot b b ≠ 0 := projDot_nonSquare_ne_zero
    have hba : projDot a b = 0 := hv.2
    let α := projDot b w₀ / projDot w₀ w₀
    let β := projDot b w₁ / projDot w₁ w₁
    let z : ZMod p × ZMod p × ZMod p :=
      (b.1 - α * w₀.1 - β * w₁.1, b.2.1 - α * w₀.2.1 - β * w₁.2.1,
       b.2.2 - α * w₀.2.2 - β * w₁.2.2)
    have hza : projDot a z = 0 := by
      have h : projDot a z = projDot a b - α * projDot a w₀ - β * projDot a w₁ := by
        dsimp only [z]; rw [projDot_def', projDot_def', projDot_def', projDot_def']; ring
      rw [h, hba, haw₀, haw₁]; ring
    have hzw0 : projDot w₀ z = 0 := by
      have h : projDot w₀ z = projDot b w₀ - α * projDot w₀ w₀ - β * projDot w₀ w₁ := by
        dsimp only [z]; rw [projDot_def', projDot_def', projDot_def', projDot_def']; ring
      rw [h, hw₀₁]; dsimp only [α]; field_simp [hw₀_ne0]; ring
    have hzw1 : projDot w₁ z = 0 := by
      have h : projDot w₁ z = projDot b w₁ - α * projDot w₀ w₁ - β * projDot w₁ w₁ := by
        dsimp only [z]; rw [projDot_def', projDot_def', projDot_def', projDot_def']; ring
      rw [h, hw₀₁]; dsimp only [β]; field_simp [hw₁_ne0]; ring
    let M : Matrix (Fin 3) (Fin 3) (ZMod p) :=
      ![![a.1, a.2.1, a.2.2], ![w₀.1, w₀.2.1, w₀.2.2], ![w₁.1, w₁.2.1, w₁.2.2]]
    have hMMT : M * Mᵀ = Matrix.diagonal ![projDot a a, projDot w₀ w₀, projDot w₁ w₁] :=
      proj_gram3 a w₀ w₁ haw₀ haw₁ hw₀₁
    have hM_det_sq : M.det ^ 2 = projDot a a * projDot w₀ w₀ * projDot w₁ w₁ := by
      have hd := congrArg Matrix.det hMMT
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, Fin.prod_univ_three] at hd
      simpa [sq, mul_assoc] using hd
    have hM_det_ne0 : M.det ≠ 0 := by
      intro hd0
      rw [hd0, zero_pow two_ne_zero] at hM_det_sq
      exact mul_ne_zero (mul_ne_zero ha_ne0 hw₀_ne0) hw₁_ne0 hM_det_sq.symm
    have hMz : M *ᵥ ![z.1, z.2.1, z.2.2] = 0 := by
      ext i; fin_cases i
      · simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, projDot_def'] using hza
      · simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, projDot_def'] using hzw0
      · simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, projDot_def'] using hzw1
    have hz_vec0 : ![z.1, z.2.1, z.2.2] = 0 := by
      have hinv := congrArg (M⁻¹ *ᵥ ·) hMz
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM_det_ne0),
        Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
    have hz0 : z = (0, 0, 0) := Prod.ext (congrFun hz_vec0 0)
      (Prod.ext (congrFun hz_vec0 1) (congrFun hz_vec0 2))
    have hb_eq : b = (α * w₀.1 + β * w₁.1, α * w₀.2.1 + β * w₁.2.1,
        α * w₀.2.2 + β * w₁.2.2) := by
      have hz1 : b.1 - α * w₀.1 - β * w₁.1 = 0 := congrArg Prod.fst hz0
      have hz2 : b.2.1 - α * w₀.2.1 - β * w₁.2.1 = 0 := congrArg (Prod.fst ∘ Prod.snd) hz0
      have hz3 : b.2.2 - α * w₀.2.2 - β * w₁.2.2 = 0 := congrArg (Prod.snd ∘ Prod.snd) hz0
      ext
      · linear_combination hz1
      · linear_combination hz2
      · linear_combination hz3
    have hbq : projDot b b = projDot w₀ w₀ * ((α - r * β) * (α + r * β)) := by
      have h : projDot b b = α ^ 2 * projDot w₀ w₀ + 2 * α * β * projDot w₀ w₁ +
          β ^ 2 * projDot w₁ w₁ := by
        rw [hb_eq, projDot_def', projDot_def', projDot_def', projDot_def']; ring
      rw [h, hw₀₁, hw₁_sq, ha_sq]; ring
    have hsub_ne0 : α - r * β ≠ 0 := fun h0 ↦ hbv_ne0 (by rw [hbq, h0, zero_mul, mul_zero])
    have hadd_ne0 : α + r * β ≠ 0 := fun h0 ↦ hbv_ne0 (by rw [hbq, h0, mul_zero, mul_zero])
    let s := Units.mk0 ((α - r * β) / (α + r * β)) (div_ne_zero hsub_ne0 hadd_ne0)
    have h2r : 2 * r / (α + r * β) ≠ 0 :=
      div_ne_zero (mul_ne_zero (two_ne_zero_zmod p hp4) hr_ne0) hadd_ne0
    have hvec_b : vecOf s = ((2 * r / (α + r * β)) * b.1, (2 * r / (α + r * β)) * b.2.1,
        (2 * r / (α + r * β)) * b.2.2) := by
      rw [hb_eq]
      have hs_val : (s : ZMod p) = (α - r * β) / (α + r * β) := rfl
      have hα_eq : r * (1 + (s : ZMod p)) = (2 * r / (α + r * β)) * α := by
        rw [hs_val]; field_simp [hadd_ne0]; ring
      have hβ_eq : 1 - (s : ZMod p) = (2 * r / (α + r * β)) * β := by
        rw [hs_val]; field_simp [hadd_ne0]; ring
      ext <;> simp only [vecOf, hα_eq, hβ_eq] <;> ring
    have hs_mem : s ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hsq
      have hsq' : IsSquare (projDot (vecOf s) (vecOf s)) := by
        rw [hvec_q s, mul_assoc]
        rcases hsq with ⟨t, ht⟩
        exact ⟨2 * r * t, by rw [ht]; ring⟩
      have hv_nsq := v.2
      rw [← (projCoord_mem_polarityNonSquareVertex_of_smul h2r hvec_b).1] at hv_nsq
      exact hv_nsq hsq'
    refine ⟨s, hs_mem, Subtype.ext ?_⟩
    rcases hptOf_spec s with ⟨c, hc, hvec_c⟩
    have heq_cb := hvec_c.symm.trans hvec_b
    have h1 : c * (projCoord (ptOf s)).1 = (2 * r / (α + r * β)) * b.1 :=
      congrArg Prod.fst heq_cb
    have h2 : c * (projCoord (ptOf s)).2.1 = (2 * r / (α + r * β)) * b.2.1 :=
      congrArg (Prod.fst ∘ Prod.snd) heq_cb
    have h3 : c * (projCoord (ptOf s)).2.2 = (2 * r / (α + r * β)) * b.2.2 :=
      congrArg (Prod.snd ∘ Prod.snd) heq_cb
    have hsmul : (projCoord (ptOf s)).1 = ((2 * r / (α + r * β)) / c) * b.1 ∧
        (projCoord (ptOf s)).2.1 = ((2 * r / (α + r * β)) / c) * b.2.1 ∧
        (projCoord (ptOf s)).2.2 = ((2 * r / (α + r * β)) / c) * b.2.2 := by
      refine ⟨?_, ?_, ?_⟩
      · rw [← inv_mul_cancel_left₀ hc (projCoord (ptOf s)).1, h1]; ring
      · rw [← inv_mul_cancel_left₀ hc (projCoord (ptOf s)).2.1, h2]; ring
      · rw [← inv_mul_cancel_left₀ hc (projCoord (ptOf s)).2.2, h3]; ring
    have hpt_eq : ptOf s = v.1 := by
      rcases hpt : ptOf s with ⟨⟩ | x' | ⟨x', y'⟩ <;> rcases hv1 : v.1 with ⟨⟩ | z' | ⟨z', w'⟩
      all_goals
        simp only [b, hpt, hv1, projCoord_inl, projCoord_inr_inl, projCoord_inr_inr,
          mul_zero, mul_one] at hsmul
      · rfl
      · exact absurd hsmul.2.1.symm (div_ne_zero h2r hc)
      · exact absurd hsmul.1.symm (div_ne_zero h2r hc)
      · exact absurd hsmul.2.1 one_ne_zero
      · rw [← hsmul.2.1, one_mul] at hsmul; exact congrArg (Sum.inr ∘ Sum.inl) hsmul.2.2
      · exact absurd hsmul.1.symm (div_ne_zero h2r hc)
      · exact absurd hsmul.1 one_ne_zero
      · exact absurd hsmul.1 one_ne_zero
      · have hd1 : (2 * r / (α + r * β)) / c = 1 := hsmul.1.symm
        exact congrArg (Sum.inr ∘ Sum.inr)
          (Prod.ext (by simpa [hd1] using hsmul.2.1) (by simpa [hd1] using hsmul.2.2))
    exact hpt_eq

/-! #### Girth `≥ 5` -/

/-- For every prime `p`, `polarityNonSquareGraph p` has extended girth at least `5`. -/
theorem five_le_egirth_polarityNonSquareGraph (p : ℕ) [Fact p.Prime] :
    ((5 : ℕ) : ℕ∞) ≤ (polarityNonSquareGraph p).egirth := by
  rw [le_egirth_iff_forall_free_cycleGraph]
  intro m hm3 hm5
  have hm_eq : m = 3 ∨ m = 4 := by omega
  rcases hm_eq with rfl | rfl
  · rintro ⟨f⟩
    let u := f 0
    let v := f 1
    let w := f 2
    have huv : (polarityNonSquareGraph p).Adj u v :=
      f.toHom.map_rel (by decide : (cycleGraph 3).Adj 0 1)
    have huw : (polarityNonSquareGraph p).Adj u w :=
      f.toHom.map_rel (by decide : (cycleGraph 3).Adj 0 2)
    have hvw : (polarityNonSquareGraph p).Adj v w :=
      f.toHom.map_rel (by decide : (cycleGraph 3).Adj 1 2)
    rw [polarityNonSquareGraph_adj] at huv huw hvw
    let a := projCoord u.1
    let b := projCoord v.1
    let c := projCoord w.1
    let B : Matrix (Fin 3) (Fin 3) (ZMod p) :=
      ![![a.1, a.2.1, a.2.2], ![b.1, b.2.1, b.2.2], ![c.1, c.2.1, c.2.2]]
    have hBBT : B * Bᵀ = Matrix.diagonal ![projDot a a, projDot b b, projDot c c] :=
      proj_gram3 a b c huv.2 huw.2 hvw.2
    have hdet_sq : IsSquare (projDot a a * projDot b b * projDot c c) := by
      refine ⟨B.det, ?_⟩
      have hd := congrArg Matrix.det hBBT
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, Fin.prod_univ_three] at hd
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Function.comp_apply, Fin.succ_zero_eq_one, Matrix.vecHead, Matrix.vecTail] at hd
      linear_combination -hd
    obtain ⟨hab_sq, hab_ne0⟩ := isSquare_mul_of_not_isSquare u.2 v.2
    exact (not_isSquare_mul_of_isSquare hab_sq hab_ne0 w.2) hdet_sq
  · rintro ⟨f⟩
    exact free_cycleGraph_four_erdosRenyiPolarityGraph p ⟨{
      toHom :=
        { toFun := fun x ↦ (f x).1
          map_rel' := fun {x y} h ↦ f.toHom.map_rel h }
      injective' := fun x y h ↦ f.injective (Subtype.ext h) }⟩

/-! #### Spectrum Lower Bound `-√p ≤ λ_min` and Hoffman Ratio Bound -/

private lemma projCoord_eq_of_minors {p : ℕ} [Fact p.Prime]
    {a b : ZMod p × ZMod p × ZMod p} (ha0 : a ≠ (0, 0, 0)) (hb0 : b ≠ (0, 0, 0))
    (h1 : a.1 * b.2.1 = a.2.1 * b.1) (h2 : a.1 * b.2.2 = a.2.2 * b.1)
    (h3 : a.2.1 * b.2.2 = a.2.2 * b.2.1) :
    ∃ c : ZMod p, c ≠ 0 ∧ a = (c * b.1, c * b.2.1, c * b.2.2) := by
  by_cases hb1 : b.1 ≠ 0
  · refine ⟨a.1 / b.1, ?_, ?_⟩
    · intro hc0
      have ha1 : a.1 = 0 := by
        have := congrArg (· * b.1) hc0; rwa [div_mul_cancel₀ _ hb1, zero_mul] at this
      have ha2 : a.2.1 = 0 :=
        (mul_eq_zero.mp (by linear_combination -h1 + b.2.1 * ha1)).resolve_right hb1
      have ha3 : a.2.2 = 0 :=
        (mul_eq_zero.mp (by linear_combination -h2 + b.2.2 * ha1)).resolve_right hb1
      exact ha0 (Prod.ext ha1 (Prod.ext ha2 ha3))
    · ext
      · simp [div_mul_cancel₀ _ hb1]
      · simp only; field_simp [hb1]; linear_combination -h1
      · simp only; field_simp [hb1]; linear_combination -h2
  · push Not at hb1
    by_cases hb2 : b.2.1 ≠ 0
    · have ha1 : a.1 = 0 :=
        (mul_eq_zero.mp (by linear_combination h1 + a.2.1 * hb1)).resolve_right hb2
      refine ⟨a.2.1 / b.2.1, ?_, ?_⟩
      · intro hc0
        have ha2 : a.2.1 = 0 := by
          have := congrArg (· * b.2.1) hc0; rwa [div_mul_cancel₀ _ hb2, zero_mul] at this
        have ha3 : a.2.2 = 0 :=
          (mul_eq_zero.mp (by linear_combination -h3 + b.2.2 * ha2)).resolve_right hb2
        exact ha0 (Prod.ext ha1 (Prod.ext ha2 ha3))
      · ext
        · simp [hb1, ha1]
        · simp [div_mul_cancel₀ _ hb2]
        · simp only; field_simp [hb2]; linear_combination -h3
    · push Not at hb2
      have hb3 : b.2.2 ≠ 0 := fun h ↦ hb0 (Prod.ext hb1 (Prod.ext hb2 h))
      have ha1 : a.1 = 0 :=
        (mul_eq_zero.mp (by linear_combination h2 + a.2.2 * hb1)).resolve_right hb3
      have ha2 : a.2.1 = 0 :=
        (mul_eq_zero.mp (by linear_combination h3 + a.2.2 * hb2)).resolve_right hb3
      refine ⟨a.2.2 / b.2.2, ?_, ?_⟩
      · intro hc0
        have ha3 : a.2.2 = 0 := by
          have := congrArg (· * b.2.2) hc0; rwa [div_mul_cancel₀ _ hb3, zero_mul] at this
        exact ha0 (Prod.ext ha1 (Prod.ext ha2 ha3))
      · ext
        · simp [hb1, ha1]
        · simp [hb2, ha2]
        · simp [div_mul_cancel₀ _ hb3]

private lemma eq_of_projCoord_smul {p : ℕ} [Fact p.Prime]
    {u v : Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p)} {c : ZMod p} (hc : c ≠ 0)
    (hce : projCoord u = (c * (projCoord v).1, c * (projCoord v).2.1, c * (projCoord v).2.2)) :
    u = v := by
  rcases hu : u with ⟨⟩ | x1 | ⟨x1, x2⟩ <;> rcases hv : v with ⟨⟩ | y1 | ⟨y1, y2⟩ <;>
    simp only [hu, hv, projCoord_inl, projCoord_inr_inl, projCoord_inr_inr, Prod.mk.injEq,
      mul_zero, mul_one] at hce
  · rfl
  · exact absurd hce.2.1.symm hc
  · exact absurd hce.1.symm hc
  · exact absurd hce.2.1 one_ne_zero
  · rw [← hce.2.1, one_mul] at hce; exact congrArg (Sum.inr ∘ Sum.inl) hce.2.2
  · exact absurd hce.1.symm hc
  · exact absurd hce.1 one_ne_zero
  · exact absurd hce.1 one_ne_zero
  · have hc1 : c = 1 := hce.1.symm
    exact congrArg (Sum.inr ∘ Sum.inr)
      (Prod.ext (by simpa [hc1] using hce.2.1) (by simpa [hc1] using hce.2.2))

private lemma exists_unique_common_orth_point {p : ℕ} [Fact p.Prime]
    {u v : Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p)} (huv : u ≠ v) :
    ∃! w : Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p),
      projDot (projCoord u) (projCoord w) = 0 ∧ projDot (projCoord v) (projCoord w) = 0 := by
  let a := projCoord u
  let b := projCoord v
  let d : ZMod p × ZMod p × ZMod p :=
    (a.2.1 * b.2.2 - a.2.2 * b.2.1,
     a.2.2 * b.1 - a.1 * b.2.2,
     a.1 * b.2.1 - a.2.1 * b.1)
  have hd_ne0 : d ≠ (0, 0, 0) := by
    intro hd0
    have ha0 : a ≠ (0, 0, 0) := by
      rcases u with ⟨⟩ | _ | ⟨_, _⟩ <;>
        simp [a, projCoord_inl, projCoord_inr_inl, projCoord_inr_inr]
    have hb0 : b ≠ (0, 0, 0) := by
      rcases v with ⟨⟩ | _ | ⟨_, _⟩ <;>
        simp [b, projCoord_inl, projCoord_inr_inl, projCoord_inr_inr]
    obtain ⟨c, hc, hce⟩ := projCoord_eq_of_minors ha0 hb0
      (sub_eq_zero.mp (congrArg (Prod.snd ∘ Prod.snd) hd0))
      (sub_eq_zero.mp (congrArg (Prod.fst ∘ Prod.snd) hd0)).symm
      (sub_eq_zero.mp (congrArg Prod.fst hd0))
    exact huv (eq_of_projCoord_smul hc hce)
  obtain ⟨w, c, hc, hwc⟩ := projCoord_eq_of_smul_vec hd_ne0
  have had : projDot a d = 0 := by dsimp only [d]; rw [projDot_def']; ring
  have hbd : projDot b d = 0 := by dsimp only [d]; rw [projDot_def']; ring
  have haw : projDot a (projCoord w) = 0 := by
    have hmul : c * projDot a (projCoord w) = projDot a d := by
      rw [hwc, projDot_def', projDot_def']; ring
    rw [had] at hmul; exact (mul_eq_zero.mp hmul).resolve_left hc
  have hbw : projDot b (projCoord w) = 0 := by
    have hmul : c * projDot b (projCoord w) = projDot b d := by
      rw [hwc, projDot_def', projDot_def']; ring
    rw [hbd] at hmul; exact (mul_eq_zero.mp hmul).resolve_left hc
  refine ⟨w, ⟨haw, hbw⟩, fun w' ⟨haw', hbw'⟩ ↦ ?_⟩
  let z := projCoord w'
  have hz0 : z ≠ (0, 0, 0) := by
    rcases w' with ⟨⟩ | _ | ⟨_, _⟩ <;>
      simp [z, projCoord_inl, projCoord_inr_inl, projCoord_inr_inr]
  rw [projDot_def'] at haw' hbw'
  have hzd1 : z.1 * d.2.1 = z.2.1 * d.1 := by
    dsimp only [d]; linear_combination -b.2.2 * haw' + a.2.2 * hbw'
  have hzd2 : z.1 * d.2.2 = z.2.2 * d.1 := by
    dsimp only [d]; linear_combination b.2.1 * haw' - a.2.1 * hbw'
  have hzd3 : z.2.1 * d.2.2 = z.2.2 * d.2.1 := by
    dsimp only [d]; linear_combination -b.1 * haw' + a.1 * hbw'
  obtain ⟨c₁, hc₁, hz_d⟩ := projCoord_eq_of_minors hz0 hd_ne0 hzd1 hzd2 hzd3
  have hc_div : c₁ * c ≠ 0 := mul_ne_zero hc₁ hc
  refine eq_of_projCoord_smul hc_div ?_
  change z = _
  rw [hz_d, hwc]
  ext <;> dsimp <;> ring

private lemma card_orth_proj (p : ℕ) [Fact p.Prime]
    (u : Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p)) :
    #(Finset.univ.filter fun v : Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p) ↦
      projDot (projCoord u) (projCoord v) = 0) = p + 1 := by
  classical
  let V₀ := Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p)
  have hsplit : ∀ f : V₀ → Prop, ∀ [DecidablePred f],
      #(Finset.univ.filter f) =
        (if f (.inl ()) then 1 else 0) +
        #(Finset.univ.filter fun x : ZMod p ↦ f (.inr (.inl x))) +
        #(Finset.univ.filter fun xy : ZMod p × ZMod p ↦ f (.inr (.inr xy))) := by
    intro f _
    have hsum : (#(Finset.univ.filter f) : ℕ) = ∑ v : V₀, if f v then 1 else 0 := by
      simp [Finset.sum_boole]
    rw [hsum, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type]
    simp [Finset.sum_boole, add_assoc]
  rw [hsplit]
  rcases u with ⟨⟩ | a | ⟨a, b⟩
  · have h0 : (if projDot (projCoord (.inl () : V₀)) (projCoord (.inl ())) = 0
        then 1 else 0) = 0 := by simp [projDot_def', projCoord_inl]
    have h1 : (Finset.univ.filter fun x : ZMod p ↦
        projDot (projCoord (.inl () : V₀)) (projCoord (.inr (.inl x))) = 0) = {0} := by
      ext x; simp [projDot_def', projCoord_inl, projCoord_inr_inl]
    have h2 : (Finset.univ.filter fun xy : ZMod p × ZMod p ↦
        projDot (projCoord (.inl () : V₀)) (projCoord (.inr (.inr xy))) = 0) =
        Finset.univ.image (fun x : ZMod p ↦ (x, 0)) := by
      ext ⟨x, y⟩; simp [projDot_def', projCoord_inl, projCoord_inr_inr, eq_comm]
    rw [h0, h1, Finset.card_singleton, h2,
      Finset.card_image_of_injective _ (fun x₁ x₂ h ↦ (Prod.ext_iff.mp h).1),
      Finset.card_univ, ZMod.card]
    ring
  · by_cases ha : a = 0
    · subst ha
      have h0 : (if projDot (projCoord (.inr (.inl 0) : V₀)) (projCoord (.inl ())) = 0
          then 1 else 0) = 1 := by simp [projDot_def', projCoord_inl, projCoord_inr_inl]
      have h1 : (Finset.univ.filter fun x : ZMod p ↦
          projDot (projCoord (.inr (.inl 0) : V₀)) (projCoord (.inr (.inl x))) = 0) = ∅ := by
        ext x; simp [projDot_def', projCoord_inr_inl]
      have h2 : (Finset.univ.filter fun xy : ZMod p × ZMod p ↦
          projDot (projCoord (.inr (.inl 0) : V₀)) (projCoord (.inr (.inr xy))) = 0) =
          Finset.univ.image (fun y : ZMod p ↦ (0, y)) := by
        ext ⟨x, y⟩; simp [projDot_def', projCoord_inr_inl, projCoord_inr_inr, eq_comm]
      rw [h0, h1, Finset.card_empty, h2,
        Finset.card_image_of_injective _ (fun y₁ y₂ h ↦ (Prod.ext_iff.mp h).2),
        Finset.card_univ, ZMod.card]
      ring
    · have h0 : (if projDot (projCoord (.inr (.inl a) : V₀)) (projCoord (.inl ())) = 0
          then 1 else 0) = 0 := by simp [projDot_def', projCoord_inl, projCoord_inr_inl, ha]
      have h1 : (Finset.univ.filter fun x : ZMod p ↦
          projDot (projCoord (.inr (.inl a) : V₀)) (projCoord (.inr (.inl x))) = 0) = {-a⁻¹} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          projDot_def', projCoord_inr_inl, zero_mul, zero_add, one_mul]
        exact ⟨fun h ↦ by
          have : a * x = -1 := by linear_combination h
          have := congrArg (a⁻¹ * ·) this
          simpa [ha] using this, fun h ↦ by rw [h]; field_simp [ha]; ring⟩
      have h2 : (Finset.univ.filter fun xy : ZMod p × ZMod p ↦
          projDot (projCoord (.inr (.inl a) : V₀)) (projCoord (.inr (.inr xy))) = 0) =
          Finset.univ.image (fun y : ZMod p ↦ (-(a * y), y)) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Prod.mk.injEq, projDot_def', projCoord_inr_inl, projCoord_inr_inr, zero_mul, zero_add,
          one_mul]
        exact ⟨fun h ↦ ⟨y, by linear_combination -h, rfl⟩, by rintro ⟨y', rfl, rfl⟩; ring⟩
      rw [h0, h1, Finset.card_singleton, h2,
        Finset.card_image_of_injective _ (fun y₁ y₂ h ↦ (Prod.ext_iff.mp h).2),
        Finset.card_univ, ZMod.card]
      ring
  · by_cases hb : b = 0
    · subst hb
      have h0 : (if projDot (projCoord (.inr (.inr (a, 0)) : V₀)) (projCoord (.inl ())) = 0
          then 1 else 0) = 1 := by simp [projDot_def', projCoord_inl, projCoord_inr_inr]
      by_cases ha : a = 0
      · subst ha
        have h1 : (Finset.univ.filter fun x : ZMod p ↦
            projDot (projCoord (.inr (.inr (0, 0)) : V₀))
              (projCoord (.inr (.inl x))) = 0) = Finset.univ := by
          ext x; simp [projDot_def', projCoord_inr_inl, projCoord_inr_inr]
        have h2 : (Finset.univ.filter fun xy : ZMod p × ZMod p ↦
            projDot (projCoord (.inr (.inr (0, 0)) : V₀))
              (projCoord (.inr (.inr xy))) = 0) = ∅ := by
          ext ⟨x, y⟩; simp [projDot_def', projCoord_inr_inr]
        rw [h0, h1, Finset.card_univ, ZMod.card, h2, Finset.card_empty]
        ring
      · have h1 : (Finset.univ.filter fun x : ZMod p ↦
            projDot (projCoord (.inr (.inr (a, 0)) : V₀))
              (projCoord (.inr (.inl x))) = 0) = ∅ := by
          ext x; simp [projDot_def', projCoord_inr_inl, projCoord_inr_inr, ha]
        have h2 : (Finset.univ.filter fun xy : ZMod p × ZMod p ↦
            projDot (projCoord (.inr (.inr (a, 0)) : V₀))
              (projCoord (.inr (.inr xy))) = 0) =
            Finset.univ.image (fun y : ZMod p ↦ (-a⁻¹, y)) := by
          ext ⟨x, y⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Prod.mk.injEq, projDot_def', projCoord_inr_inr, one_mul, zero_mul, add_zero]
          exact ⟨fun h ↦ ⟨y, by
            have : a * x = -1 := by linear_combination h
            have := congrArg (a⁻¹ * ·) this
            simpa [ha] using this.symm, rfl⟩,
            by rintro ⟨y', rfl, rfl⟩; field_simp [ha]; ring⟩
        rw [h0, h1, Finset.card_empty, h2,
          Finset.card_image_of_injective _ (fun y₁ y₂ h ↦ (Prod.ext_iff.mp h).2),
          Finset.card_univ, ZMod.card]
        ring
    · have h0 : (if projDot (projCoord (.inr (.inr (a, b)) : V₀)) (projCoord (.inl ())) = 0
          then 1 else 0) = 0 := by simp [projDot_def', projCoord_inl, projCoord_inr_inr, hb]
      have h1 : (Finset.univ.filter fun x : ZMod p ↦
          projDot (projCoord (.inr (.inr (a, b)) : V₀))
            (projCoord (.inr (.inl x))) = 0) = {-(a * b⁻¹)} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          projDot_def', projCoord_inr_inl, projCoord_inr_inr, mul_zero, zero_add, mul_one]
        exact ⟨fun h ↦ by
          have : b * x = -a := by linear_combination h
          have := congrArg (b⁻¹ * ·) this
          simpa [hb, mul_comm, neg_mul] using this,
          fun h ↦ by rw [h]; field_simp [hb]; ring⟩
      have h2 : (Finset.univ.filter fun xy : ZMod p × ZMod p ↦
          projDot (projCoord (.inr (.inr (a, b)) : V₀))
            (projCoord (.inr (.inr xy))) = 0) =
          Finset.univ.image (fun x : ZMod p ↦ (x, -(1 + a * x) * b⁻¹)) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Prod.mk.injEq, projDot_def', projCoord_inr_inr, one_mul]
        exact ⟨fun h ↦ ⟨x, rfl, by
          have : b * y = -(1 + a * x) := by linear_combination h
          have := congrArg (b⁻¹ * ·) this
          have : -(1 + a * x) * b⁻¹ = y := by simpa [hb, mul_comm] using this.symm
          exact this⟩,
          by rintro ⟨x', rfl, rfl⟩; field_simp [hb]; ring⟩
      rw [h0, h1, Finset.card_singleton, h2,
        Finset.card_image_of_injective _ (fun x₁ x₂ h ↦ (Prod.ext_iff.mp h).1),
        Finset.card_univ, ZMod.card]
      ring

private lemma quad_M0_ge_neg_sqrt (p : ℕ) [Fact p.Prime] :
    let V₀ := Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p)
    let M₀ : Matrix V₀ V₀ ℝ := Matrix.of fun u v ↦
      if projDot (projCoord u) (projCoord v) = 0 then 1 else 0
    ∀ x : V₀ → ℝ, -Real.sqrt p * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M₀ *ᵥ x) := by
  classical
  intro V₀ M₀ x
  have hM₀_symm : M₀.IsSymm := by
    ext u v
    simp only [M₀, Matrix.transpose_apply, Matrix.of_apply, projDot_symm]
  have hsymm_quad : ∀ p₁ q₁ : V₀ → ℝ, p₁ ⬝ᵥ (M₀ *ᵥ q₁) = q₁ ⬝ᵥ (M₀ *ᵥ p₁) := fun p₁ q₁ ↦ by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    have heq : M₀ u v = M₀ v u := congrFun (congrFun hM₀_symm.eq v) u
    rw [heq]; ring
  have hM₀_sq : M₀ * M₀ = (p : ℝ) • (1 : Matrix V₀ V₀ ℝ) + Matrix.of fun _ _ ↦ 1 := by
    ext u v
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul, M₀]
    have hprod_ite : ∀ w : V₀,
        (if projDot (projCoord u) (projCoord w) = 0 then (1 : ℝ) else 0) *
        (if projDot (projCoord w) (projCoord v) = 0 then 1 else 0) =
        if projDot (projCoord u) (projCoord w) = 0 ∧
            projDot (projCoord v) (projCoord w) = 0 then 1 else 0 := fun w ↦ by
      rw [projDot_symm (projCoord w) (projCoord v)]
      by_cases hu : projDot (projCoord u) (projCoord w) = 0 <;>
        by_cases hv : projDot (projCoord v) (projCoord w) = 0 <;>
        simp [hu, hv]
    simp_rw [hprod_ite, Finset.sum_boole]
    by_cases huv : u = v
    · subst huv
      have heq : Finset.univ.filter (fun w : V₀ ↦
          projDot (projCoord u) (projCoord w) = 0 ∧ projDot (projCoord u) (projCoord w) = 0) =
          Finset.univ.filter (fun w : V₀ ↦ projDot (projCoord u) (projCoord w) = 0) := by
        ext w; simp
      rw [heq, card_orth_proj p u]
      simp
    · obtain ⟨w₀, hw₀, hw₀_uniq⟩ := exists_unique_common_orth_point huv
      have heq : Finset.univ.filter (fun w : V₀ ↦
          projDot (projCoord u) (projCoord w) = 0 ∧ projDot (projCoord v) (projCoord w) = 0) =
          {w₀} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hw ↦ hw₀_uniq w hw, fun hw ↦ hw ▸ hw₀⟩
      rw [heq, Finset.card_singleton]; simp [huv]
  have hM₀_row : M₀ *ᵥ (fun _ : V₀ ↦ (1 : ℝ)) = ((p : ℝ) + 1) • fun _ : V₀ ↦ (1 : ℝ) := by
    ext u
    simp only [Matrix.mulVec, dotProduct, M₀, Matrix.of_apply, mul_one, Pi.smul_apply, smul_eq_mul,
      Finset.sum_boole]
    rw [card_orth_proj p u]
    push_cast; ring
  let n₀ : ℝ := Fintype.card V₀
  have hn₀_pos : 0 < n₀ := Nat.cast_pos.mpr Fintype.card_pos
  let c : ℝ := (∑ u : V₀, x u) / n₀
  let z : V₀ → ℝ := fun u ↦ x u - c
  have hz_sum : ∑ u : V₀, z u = 0 := by
    simp only [z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change ∑ u : V₀, x u - n₀ * ((∑ u : V₀, x u) / n₀) = 0
    field_simp [hn₀_pos.ne']
    ring
  have hx_eq : x = (fun _ ↦ c) + z := by ext u; simp [z]
  have hx_norm : x ⬝ᵥ x = c ^ 2 * n₀ + z ⬝ᵥ z := by
    rw [hx_eq, add_dotProduct, dotProduct_add, dotProduct_add]
    have hcz : (fun _ : V₀ ↦ c) ⬝ᵥ z = 0 := by
      simp only [dotProduct, ← Finset.mul_sum, hz_sum, mul_zero]
    have hzc : z ⬝ᵥ (fun _ : V₀ ↦ c) = 0 := by
      simp only [dotProduct, ← Finset.sum_mul, hz_sum, zero_mul]
    have hcc : (fun _ : V₀ ↦ c) ⬝ᵥ (fun _ : V₀ ↦ c) = c ^ 2 * n₀ := by
      simp [dotProduct, n₀]; ring
    rw [hcz, hzc, hcc]; ring
  have hJ_z : (Matrix.of (fun _ _ : V₀ ↦ (1 : ℝ))) *ᵥ z = 0 := by
    ext u; simp [Matrix.mulVec, dotProduct, hz_sum]
  have hM₀_sq_z : M₀ *ᵥ (M₀ *ᵥ z) = (p : ℝ) • z := by
    rw [Matrix.mulVec_mulVec, hM₀_sq, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, hJ_z, add_zero]
  have hcs : (z ⬝ᵥ (M₀ *ᵥ z)) ^ 2 ≤ (z ⬝ᵥ z) * ((M₀ *ᵥ z) ⬝ᵥ (M₀ *ᵥ z)) := by
    simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z (M₀ *ᵥ z)
  have hMzz : (M₀ *ᵥ z) ⬝ᵥ (M₀ *ᵥ z) = (p : ℝ) * (z ⬝ᵥ z) := by
    calc (M₀ *ᵥ z) ⬝ᵥ (M₀ *ᵥ z) = z ⬝ᵥ (M₀ *ᵥ (M₀ *ᵥ z)) := (hsymm_quad z (M₀ *ᵥ z)).symm
      _ = z ⬝ᵥ ((p : ℝ) • z) := by rw [hM₀_sq_z]
      _ = (p : ℝ) * (z ⬝ᵥ z) := by rw [dotProduct_smul, smul_eq_mul]
  rw [hMzz] at hcs
  have hz_bound : -Real.sqrt p * (z ⬝ᵥ z) ≤ z ⬝ᵥ (M₀ *ᵥ z) := by
    have hsq : (z ⬝ᵥ (M₀ *ᵥ z)) ^ 2 ≤ (Real.sqrt p * (z ⬝ᵥ z)) ^ 2 := by
      calc (z ⬝ᵥ (M₀ *ᵥ z)) ^ 2 ≤ (z ⬝ᵥ z) * ((p : ℝ) * (z ⬝ᵥ z)) := hcs
        _ = (Real.sqrt p * (z ⬝ᵥ z)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]; ring
    have hnonneg : 0 ≤ Real.sqrt p * (z ⬝ᵥ z) :=
      mul_nonneg (Real.sqrt_nonneg p) (Finset.sum_nonneg fun u _ ↦ mul_self_nonneg (z u))
    linarith [(abs_le_of_sq_le_sq' hsq hnonneg).1]
  have hM₀_c : M₀ *ᵥ (fun _ : V₀ ↦ c) = (((p : ℝ) + 1) * c) • (fun _ : V₀ ↦ (1 : ℝ)) := by
    have hc1 : (fun _ : V₀ ↦ c) = c • (fun _ : V₀ ↦ (1 : ℝ)) := by ext u; simp
    rw [hc1, Matrix.mulVec_smul, hM₀_row, smul_smul, mul_comm]
  have hxMx : x ⬝ᵥ (M₀ *ᵥ x) = ((p : ℝ) + 1) * c ^ 2 * n₀ + z ⬝ᵥ (M₀ *ᵥ z) := by
    rw [hx_eq, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hM₀_c]
    have h1 : (fun _ : V₀ ↦ c) ⬝ᵥ (((p : ℝ) + 1) * c) • (fun _ : V₀ ↦ (1 : ℝ)) =
        ((p : ℝ) + 1) * c ^ 2 * n₀ := by
      simp [dotProduct, n₀]; ring
    have h2 : (fun _ : V₀ ↦ c) ⬝ᵥ (M₀ *ᵥ z) = 0 := by
      rw [hsymm_quad, hM₀_c]
      simp [dotProduct, ← Finset.sum_mul, hz_sum]
    have h3 : z ⬝ᵥ (((p : ℝ) + 1) * c) • (fun _ : V₀ ↦ (1 : ℝ)) = 0 := by
      simp [dotProduct, ← Finset.sum_mul, hz_sum]
    rw [h1, h2, h3]; ring
  have hcn : 0 ≤ ((p : ℝ) + 1 + Real.sqrt p) * c ^ 2 * n₀ := by positivity
  rw [hx_norm, hxMx]; linarith

/-- Every eigenvalue of `(polarityNonSquareGraph p).adjMatrix ℝ` is at least `-Real.sqrt p`. -/
theorem neg_sqrt_le_eigenvalues_polarityNonSquareGraph (p : ℕ) [Fact p.Prime]
    (i : Fin (Fintype.card (polarityNonSquareVertex p))) :
    -Real.sqrt p ≤
      ((polarityNonSquareGraph p).isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀ i := by
  let V₀ := Unit ⊕ ZMod p ⊕ (ZMod p × ZMod p)
  let M₀ : Matrix V₀ V₀ ℝ := Matrix.of fun u v ↦
    if projDot (projCoord u) (projCoord v) = 0 then 1 else 0
  let G := polarityNonSquareGraph p
  let A := G.adjMatrix ℝ
  let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
  let e : Fin (Fintype.card (polarityNonSquareVertex p)) ≃ polarityNonSquareVertex p :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  let y : polarityNonSquareVertex p → ℝ := (hA.eigenvectorBasis (e i)).ofLp
  have hy_norm : y ⬝ᵥ y = 1 := by
    have hsq := congrArg (· ^ 2) (hA.eigenvectorBasis.norm_eq_one (e i))
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      one_pow] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    simpa only [y, dotProduct, sq] using hsq
  have hy_eig : A *ᵥ y = hA.eigenvalues₀ i • y := by
    have h := hA.mulVec_eigenvectorBasis (e i)
    rwa [hA.eigenvalues_apply_equivOfCardEq] at h
  let x : V₀ → ℝ := fun u ↦ ∑ v : polarityNonSquareVertex p, if v.1 = u then y v else 0
  have hx_at : ∀ v : polarityNonSquareVertex p, x v.1 = y v := fun v ↦ by
    dsimp only [x]
    rw [Finset.sum_eq_single v]
    · simp
    · intro w _ hwv
      by_cases h : w.1 = v.1
      · exact absurd (Subtype.ext h) hwv
      · simp [h]
    · intro hv; exact absurd (Finset.mem_univ v) hv
  have hsum_x : ∀ f : V₀ → ℝ,
      (∑ u : V₀, x u * f u) = ∑ v : polarityNonSquareVertex p, y v * f v.1 := fun f ↦ by
      simp_rw [x, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp_rw [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
      simp
  have hx_norm : x ⬝ᵥ x = y ⬝ᵥ y := by
    simp only [dotProduct, hsum_x]
    refine Finset.sum_congr rfl fun v _ ↦ by rw [hx_at v]
  have hx_Mx : x ⬝ᵥ (M₀ *ᵥ x) = y ⬝ᵥ (A *ᵥ y) := by
    have hM_row : ∀ u : polarityNonSquareVertex p, (M₀ *ᵥ x) u.1 = (A *ᵥ y) u := fun u ↦ by
      simp only [Matrix.mulVec, dotProduct, M₀, Matrix.of_apply, A]
      have hcomm : ∀ w : V₀,
          (if projDot (projCoord u.1) (projCoord w) = 0 then (1 : ℝ) else 0) * x w =
          x w * (if projDot (projCoord u.1) (projCoord w) = 0 then (1 : ℝ) else 0) :=
        fun w ↦ mul_comm _ _
      simp_rw [hcomm, hsum_x]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [adjMatrix_apply, mul_comm (y v)]
      congr 1
      by_cases huv : u = v
      · subst huv
        have hne : projDot (projCoord u.1) (projCoord u.1) ≠ 0 := projDot_nonSquare_ne_zero
        simp [hne]
      · simp [G, polarityNonSquareGraph_adj, huv]
    simp only [dotProduct, hsum_x]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [hM_row v]
  have hbound : -Real.sqrt p * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M₀ *ᵥ x) := quad_M0_ge_neg_sqrt p x
  simp only [hx_norm, hx_Mx, hy_eig, dotProduct_smul, smul_eq_mul, hy_norm, mul_one] at hbound
  exact hbound

private lemma eigenvalues₀_zero_adjMatrix_eq_of_isRegularOfDegree {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    ((G.isSymm_adjMatrix (α := ℝ)).isHermitian).eigenvalues₀ ⟨0, Fintype.card_pos⟩ = (k : ℝ) := by
  let A := G.adjMatrix ℝ
  have hSymm : A.IsSymm := G.isSymm_adjMatrix (α := ℝ)
  let hA := hSymm.isHermitian
  have hmax_le : hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ (k : ℝ) := by
    let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
    let i0 : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
    let y : V → ℝ := (hA.eigenvectorBasis (e i0)).ofLp
    have hy_norm : y ⬝ᵥ y = 1 := by
      have hsq := congrArg (· ^ 2) (hA.eigenvectorBasis.norm_eq_one (e i0))
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        one_pow] at hsq
      simp only [Real.norm_eq_abs, sq_abs] at hsq
      simpa only [y, dotProduct, sq] using hsq
    have hy_eig : A *ᵥ y = hA.eigenvalues₀ i0 • y := by
      have h := hA.mulVec_eigenvectorBasis (e i0)
      rwa [hA.eigenvalues_apply_equivOfCardEq] at h
    have hdiff_nonneg : 0 ≤ ∑ u : V, ∑ v : V, A u v * (y u - y v) ^ 2 :=
      Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ by
        refine mul_nonneg ?_ (sq_nonneg _)
        simp only [A, adjMatrix_apply]; split_ifs <;> norm_num
    have hrow : ∀ u : V, ∑ v : V, A u v = (k : ℝ) := fun u ↦ by
      simp only [A, adjMatrix_apply, Finset.sum_boole]
      rw [show Finset.univ.filter (fun v ↦ G.Adj u v) = G.neighborFinset u by
        ext v; simp [mem_neighborFinset], card_neighborFinset_eq_degree, hreg u]
    have hexp : ∑ u : V, ∑ v : V, A u v * (y u - y v) ^ 2 =
        2 * (k : ℝ) * (y ⬝ᵥ y) - 2 * (y ⬝ᵥ (A *ᵥ y)) := by
      have hsq : ∀ u v : V, A u v * (y u - y v) ^ 2 =
          A u v * y u ^ 2 + A u v * y v ^ 2 - 2 * (y u * (A u v * y v)) := fun u v ↦ by ring
      simp_rw [hsq, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h1 : ∑ u : V, ∑ v : V, A u v * y u ^ 2 = (k : ℝ) * (y ⬝ᵥ y) := by
        simp_rw [← Finset.sum_mul, hrow, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ by ring
      have h2 : ∑ u : V, ∑ v : V, A u v * y v ^ 2 = (k : ℝ) * (y ⬝ᵥ y) := by
        rw [Finset.sum_comm]
        have hcol : ∀ v : V, ∑ u : V, A u v = (k : ℝ) := fun v ↦ by
          have : ∀ u : V, A u v = A v u := fun u ↦ congrFun (congrFun hSymm.eq v) u
          simp_rw [this]; exact hrow v
        simp_rw [← Finset.sum_mul, hcol, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ by ring
      have h3 : ∑ u : V, ∑ v : V, 2 * (y u * (A u v * y v)) = 2 * (y ⬝ᵥ (A *ᵥ y)) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [h1, h2, h3]; ring
    rw [hexp, hy_eig, dotProduct_smul, smul_eq_mul, hy_norm, mul_one] at hdiff_nonneg
    linarith
  have hle_max : (k : ℝ) ≤ hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    have h1 : A *ᵥ (fun _ : V ↦ (1 : ℝ)) = (k : ℝ) • fun _ : V ↦ (1 : ℝ) := by
      ext v; exact G.adjMatrix_mulVec_const_apply_of_regular hreg
    have hray := dotProduct_mulVec_le_eigenvalues₀_zero hSymm (fun _ : V ↦ (1 : ℝ))
    rw [h1, dotProduct_smul, smul_eq_mul] at hray
    have hpos : (0 : ℝ) < (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ fun _ : V ↦ (1 : ℝ) := by
      simp [dotProduct, Fintype.card_pos]
    exact le_of_mul_le_mul_right hray hpos
  exact le_antisymm hmax_le hle_max

/-- **Ratio-bound evaluation on `polarityNonSquareGraph p`**: for every prime `p ≡ 3 (mod 4)`,
with `n = p * (p + 1) / 2` vertices and `k = (p - 1) / 2`, the graph satisfies
`α(G) ≤ α_q(G) ≤ |λ_min / (λ_max - λ_min)| * n ≤ 4 * n ^ (3 / 4)`. -/
theorem polarityNonSquareGraph_ratio_bound (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    let G := polarityNonSquareGraph p
    let n := Fintype.card (polarityNonSquareVertex p)
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let lamMin :=
      hA.eigenvalues₀ ⟨n - 1, Nat.sub_lt (card_polarityNonSquareVertex_pos p hp4) one_pos⟩
    let lamMax := hA.eigenvalues₀ ⟨0, card_polarityNonSquareVertex_pos p hp4⟩
    (G.indepNum : ℝ) ≤ (G.quantumIndepNum : ℝ) ∧
      (G.quantumIndepNum : ℝ) ≤ |lamMin / (lamMax - lamMin)| * (n : ℝ) ∧
      |lamMin / (lamMax - lamMin)| * (n : ℝ) ≤ 4 * (n : ℝ) ^ ((3 : ℝ) / 4) := by
  intro G n hA lamMin lamMax
  have hn_pos : 0 < n := card_polarityNonSquareVertex_pos p hp4
  have hp3 : 3 ≤ p := by
    have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
    omega
  have : Nonempty (polarityNonSquareVertex p) := Fintype.card_pos_iff.mp hn_pos
  have hreg := isRegularOfDegree_polarityNonSquareGraph p hp4
  have hk1 : 1 ≤ (p - 1) / 2 := by omega
  have hlamMax : lamMax = (((p - 1) / 2 : ℕ) : ℝ) :=
    eigenvalues₀_zero_adjMatrix_eq_of_isRegularOfDegree hreg
  have hlamMin_lt : lamMin < 0 := G.eigenvalues₀_last_adjMatrix_lt_zero hreg hk1
  have hlamMin_ge : -Real.sqrt p ≤ lamMin :=
    neg_sqrt_le_eigenvalues_polarityNonSquareGraph p ⟨n - 1, Nat.sub_lt hn_pos one_pos⟩
  have hk_pos : (0 : ℝ) < ((p - 1) / 2 : ℕ) := Nat.cast_pos.mpr hk1
  have hdenom_pos : 0 < lamMax - lamMin := by linarith
  have habs_eq : |lamMin / (lamMax - lamMin)| * (n : ℝ) =
      -(n : ℝ) * lamMin / (((p - 1) / 2 : ℕ) - lamMin) := by
    rw [abs_of_neg (div_neg_of_neg_of_pos hlamMin_lt hdenom_pos), hlamMax]
    ring
  refine ⟨by exact_mod_cast G.indepNum_le_quantumIndepNum, ?_, ?_⟩
  · rw [habs_eq]
    exact G.quantumIndepNum_le_hoffman_ratio hreg hk1
  · rw [habs_eq]
    have hnum_le : -(n : ℝ) * lamMin ≤ (n : ℝ) * Real.sqrt p := by
      have : -lamMin ≤ Real.sqrt p := by linarith
      simpa [neg_mul] using mul_le_mul_of_nonneg_left this (Nat.cast_nonneg n)
    have hden_ge : (((p - 1) / 2 : ℕ) : ℝ) ≤ (((p - 1) / 2 : ℕ) : ℝ) - lamMin := by linarith
    have hstep1 : -(n : ℝ) * lamMin / (((p - 1) / 2 : ℕ) - lamMin) ≤
        (n : ℝ) * Real.sqrt p / (((p - 1) / 2 : ℕ) : ℝ) :=
      div_le_div₀ (by positivity) hnum_le hk_pos hden_ge
    have hn_le_p2 : (n : ℝ) ≤ (p : ℝ) ^ 2 := by
      have hn_eq : n = p * (p + 1) / 2 := card_polarityNonSquareVertex p hp4
      have hnat : p * (p + 1) / 2 ≤ p ^ 2 := by
        rw [Nat.div_le_iff_le_mul_add_pred (by decide)]
        nlinarith
      exact_mod_cast hn_eq ▸ hnat
    have hn_pos_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have h14_le : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ Real.sqrt p := by
      have hp_rpow : Real.sqrt p = ((p : ℝ) ^ 2) ^ ((1 : ℝ) / 4) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
        norm_num
      rw [hp_rpow]
      exact Real.rpow_le_rpow hn_pos_r.le hn_le_p2 (by norm_num)
    have hnsqrt : (n : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt p ≤ (p : ℝ) := by
      calc (n : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt p
          ≤ Real.sqrt p * Real.sqrt p := mul_le_mul_of_nonneg_right h14_le (Real.sqrt_nonneg p)
        _ = (p : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg p)
    have hp_le_4k : (p : ℝ) ≤ 4 * (((p - 1) / 2 : ℕ) : ℝ) := by
      have h2dvd : 2 ∣ p - 1 := by omega
      have h4k : 4 * ((p - 1) / 2) = 2 * (p - 1) := by
        have := Nat.mul_div_cancel' h2dvd; omega
      have hnat : p ≤ 4 * ((p - 1) / 2) := by omega
      exact_mod_cast hnat
    have hn_split : (n : ℝ) = (n : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hn_pos_r]; norm_num
    have hstep2 : (n : ℝ) * Real.sqrt p / (((p - 1) / 2 : ℕ) : ℝ) ≤
        4 * (n : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [div_le_iff₀ hk_pos]
      calc (n : ℝ) * Real.sqrt p
          = (n : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt p := by
              rw [← hn_split]
        _ = (n : ℝ) ^ ((3 : ℝ) / 4) * ((n : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt p) := by ring
        _ ≤ (n : ℝ) ^ ((3 : ℝ) / 4) * (p : ℝ) :=
              mul_le_mul_of_nonneg_left hnsqrt (by positivity)
        _ ≤ (n : ℝ) ^ ((3 : ℝ) / 4) * (4 * (((p - 1) / 2 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hp_le_4k (by positivity)
        _ = 4 * (n : ℝ) ^ ((3 : ℝ) / 4) * (((p - 1) / 2 : ℕ) : ℝ) := by ring
    exact hstep1.trans hstep2

end PolarityNonSquare

end SimpleGraph

end Papers.arxiv_2312_04925
