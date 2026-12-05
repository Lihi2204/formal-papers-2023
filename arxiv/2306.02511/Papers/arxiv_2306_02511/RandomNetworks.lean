module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Aguilar-Sanchez, J. A. Mendez-Bermudez,
   Jose M. Rodriguez, Jose M. Sigarreta, "Multiplicative topological indices: Analytical
   properties and application to random networks", arXiv:2306.02511,
   https://arxiv.org/abs/2306.02511. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RandomGraph
public import Papers.arxiv_2306_02511.Indices

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Random Network Models and Dense-Limit Scaling Laws for Multiplicative Indices

Formalization of the dense-limit scaling functions, exact regular and complete-bipartite
realizations, Erdős–Rényi expected degrees and edge counts, random geometric graph connection
probabilities, bipartite random network scaling reductions, and the universal scaling law of
Section 3 and Section 4.

## Main declarations

- `Papers.«arxiv-2306.02511».nkScaling`,
  `Papers.«arxiv-2306.02511».mulFirstZagrebVertexScaling`,
  `Papers.«arxiv-2306.02511».mulSecondZagrebScaling`,
  `Papers.«arxiv-2306.02511».mulFirstZagrebStarScaling`,
  `Papers.«arxiv-2306.02511».mulRandicScaling`,
  `Papers.«arxiv-2306.02511».mulHarmonicScaling`,
  `Papers.«arxiv-2306.02511».mulSumConnectivityScaling`,
  `Papers.«arxiv-2306.02511».mulInverseDegreeScaling`,
  `Papers.«arxiv-2306.02511».mulGeometricArithmeticScaling`.
- `Papers.«arxiv-2306.02511».IsRegularOfDegree.log_narumiKatayamaIndex_div_card`,
  `Papers.«arxiv-2306.02511».IsRegularOfDegree.log_mulFirstZagrebVertexIndex_div_card`,
  `Papers.«arxiv-2306.02511».IsRegularOfDegree.log_mulSecondZagrebIndex_div_card`,
  `Papers.«arxiv-2306.02511».IsRegularOfDegree.log_mulFirstZagrebStarIndex_div_card`,
  `Papers.«arxiv-2306.02511».IsRegularOfDegree.log_mulRandicIndex_div_card`,
  `Papers.«arxiv-2306.02511».IsRegularOfDegree.log_mulHarmonicIndex_div_card`,
  `Papers.«arxiv-2306.02511».IsRegularOfDegree.log_mulSumConnectivityIndex_div_card`,
  `Papers.«arxiv-2306.02511».IsRegularOfDegree.log_mulInverseDegreeIndex_div_card`,
  `Papers.«arxiv-2306.02511».IsRegularOfDegree.log_mulGeometricArithmeticIndex_div_card`.
- `Papers.«arxiv-2306.02511».erExpectedDegree`,
  `Papers.«arxiv-2306.02511».integral_erdosRenyiMeasure_degree`,
  `Papers.«arxiv-2306.02511».integral_erdosRenyiMeasure_card_edgeFinset`.
- `Papers.«arxiv-2306.02511».rgConnectionProb`, `Papers.«arxiv-2306.02511».rgExpectedDegree`,
  `Papers.«arxiv-2306.02511».continuousOn_rgConnectionProb`.
- `Papers.«arxiv-2306.02511».bipartiteExpectedDegreeLeft`,
  `Papers.«arxiv-2306.02511».bipartiteExpectedDegreeRight`,
  `Papers.«arxiv-2306.02511».bipartiteExpectedEdges_eq`,
  `Papers.«arxiv-2306.02511».log_mulSecondZagrebIndex_completeBipartiteGraph`,
  `Papers.«arxiv-2306.02511».bipartite_equal_size_scaling_universality`.

## Source correspondence

Corresponds to `multiplicative_v5.tex` (`arXiv:2306.02511v5`):
- `\label{ER}`, Eqs. (`\ref{k}`)–(`\ref{mIDofGER}`) (Section 3.1): `erExpectedDegree`,
  `nkScaling`–`mulInverseDegreeScaling`, `integral_erdosRenyiMeasure_degree`,
  `integral_erdosRenyiMeasure_card_edgeFinset`, and `IsRegularOfDegree.log_*_div_card`.
- `\label{RG}`, Eqs. (`\ref{kRG}`)–(`\ref{mIDofGRG}`) (Section 3.2): `rgConnectionProb`,
  `rgExpectedDegree`, `continuousOn_rgConnectionProb`, and scaling identities.
- `\label{BR}`, Eqs. (`\ref{kBR}`)–(`\ref{mIDofGBR}`) (Section 3.3):
  `bipartiteExpectedDegreeLeft`, `bipartiteExpectedDegreeRight`, `bipartiteExpectedEdges_eq`,
  bipartite scaling functions, complete-bipartite realizations, and
  `bipartite_equal_size_scaling_universality`.
- `\label{Conclusions}`, Eq. (`\ref{fofk}`) and $GA_\Pi$ remark (Section 4):
  `bipartite_equal_size_scaling_universality` and `mulGeometricArithmeticScaling`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SimpleGraph Set
open scoped Finset unitInterval

namespace Papers.arxiv_2306_02511

section DenseLimitScaling

/-- Dense-limit scaling function for the Narumi–Katayama index: $f_{NK}(d) = \ln d$. -/
noncomputable def nkScaling (d : ℝ) : ℝ := Real.log d

/-- Dense-limit scaling function for the first multiplicative Zagreb index:
$f_{\Pi_1}(d) = 2 \ln d$. -/
noncomputable def mulFirstZagrebVertexScaling (d : ℝ) : ℝ := 2 * Real.log d

/-- Dense-limit scaling function for the second multiplicative Zagreb index:
$f_{\Pi_2}(d) = d \ln d$. -/
noncomputable def mulSecondZagrebScaling (d : ℝ) : ℝ := d * Real.log d

/-- Dense-limit scaling function for the modified first multiplicative Zagreb index:
$f_{\Pi_1^*}(d) = \frac{1}{2} d \ln(2d)$. -/
noncomputable def mulFirstZagrebStarScaling (d : ℝ) : ℝ := (1 / 2) * d * Real.log (2 * d)

/-- Dense-limit scaling function for the multiplicative Randić connectivity index:
$f_{R_\Pi}(d) = -\frac{1}{2} d \ln d$. -/
noncomputable def mulRandicScaling (d : ℝ) : ℝ := -(1 / 2) * d * Real.log d

/-- Dense-limit scaling function for the multiplicative harmonic index:
$f_{H_\Pi}(d) = -\frac{1}{2} d \ln d$. -/
noncomputable def mulHarmonicScaling (d : ℝ) : ℝ := -(1 / 2) * d * Real.log d

/-- Dense-limit scaling function for the multiplicative sum-connectivity index:
$f_{\chi_\Pi}(d) = -\frac{\ln 2}{4} d - \frac{1}{4} d \ln d$. -/
noncomputable def mulSumConnectivityScaling (d : ℝ) : ℝ :=
  -(Real.log 2 / 4) * d - (1 / 4) * d * Real.log d

/-- Dense-limit scaling function for the multiplicative inverse degree index:
$f_{ID_\Pi}(d) = \frac{\ln 2}{2} d - d \ln d$. -/
noncomputable def mulInverseDegreeScaling (d : ℝ) : ℝ :=
  (Real.log 2 / 2) * d - d * Real.log d

/-- Dense-limit scaling function for the multiplicative geometric-arithmetic index:
$f_{GA_\Pi}(d) = 0$. -/
def mulGeometricArithmeticScaling (_d : ℝ) : ℝ := 0

private lemma regular_card_edgeFinset_div_card {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ) = (d : ℝ) / 2 := by
  have hhand := G.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : V, G.degree v = Fintype.card V * d := by
    simp [hreg.degree_eq, smul_eq_mul]
  rw [hsum] at hhand
  have hhand_r : (Fintype.card V : ℝ) * (d : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
    exact_mod_cast hhand
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  field_simp [hn_pos.ne']
  linarith

/-- Exact normalized log Narumi–Katayama index on a `d`-regular graph (`d ≥ 1`). -/
theorem IsRegularOfDegree.log_narumiKatayamaIndex_div_card {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hreg : G.IsRegularOfDegree d) :
    Real.log (narumiKatayamaIndex G) / (Fintype.card V : ℝ) = nkScaling (d : ℝ) := by
  have hdeg : ∀ u : V, 0 < G.degree u := fun u ↦ by rw [hreg u]; omega
  rw [log_narumiKatayamaIndex G hdeg]
  have hsum : ∑ u : V, Real.log (G.degree u : ℝ) = (Fintype.card V : ℝ) * Real.log (d : ℝ) := by
    simp [hreg.degree_eq]
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [hsum, mul_div_cancel_left₀ _ hn_pos.ne', nkScaling]

/-- Exact normalized log first multiplicative Zagreb index on a `d`-regular graph (`d ≥ 1`). -/
theorem IsRegularOfDegree.log_mulFirstZagrebVertexIndex_div_card {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hreg : G.IsRegularOfDegree d) :
    Real.log (mulFirstZagrebVertexIndex G) / (Fintype.card V : ℝ) =
      mulFirstZagrebVertexScaling (d : ℝ) := by
  rw [mulFirstZagrebVertexIndex_eq_narumiKatayamaIndex_sq, Real.log_pow, Nat.cast_ofNat,
    mul_div_assoc, IsRegularOfDegree.log_narumiKatayamaIndex_div_card hd hreg, nkScaling,
    mulFirstZagrebVertexScaling]

/-- Exact normalized log second multiplicative Zagreb index on a `d`-regular graph (`d ≥ 1`). -/
theorem IsRegularOfDegree.log_mulSecondZagrebIndex_div_card {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hreg : G.IsRegularOfDegree d) :
    Real.log (G.mulSecondZagrebIndex) / (Fintype.card V : ℝ) =
      mulSecondZagrebScaling (d : ℝ) := by
  have _ := hd
  rw [hreg.mulSecondZagrebIndex_eq, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat,
    mul_div_right_comm, mul_div_assoc, regular_card_edgeFinset_div_card hreg,
    mulSecondZagrebScaling]
  ring

/-- Exact normalized log modified first multiplicative Zagreb index on a `d`-regular graph
(`d ≥ 1`). -/
theorem IsRegularOfDegree.log_mulFirstZagrebStarIndex_div_card {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hreg : G.IsRegularOfDegree d) :
    Real.log (G.mulFirstZagrebIndex) / (Fintype.card V : ℝ) =
      mulFirstZagrebStarScaling (d : ℝ) := by
  have _ := hd
  rw [hreg.mulFirstZagrebIndex_eq, Real.log_pow, mul_div_right_comm,
    regular_card_edgeFinset_div_card hreg, mulFirstZagrebStarScaling]
  ring

/-- Exact normalized log multiplicative Randić index on a `d`-regular graph (`d ≥ 1`). -/
theorem IsRegularOfDegree.log_mulRandicIndex_div_card {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hreg : G.IsRegularOfDegree d) :
    Real.log (mulRandicIndex G) / (Fintype.card V : ℝ) = mulRandicScaling (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [mulRandicIndex_def, hreg.edgeDegreeProd_eq, Real.log_pow, mul_div_right_comm,
    regular_card_edgeFinset_div_card hreg, ← sq, Real.sqrt_sq hd_pos.le, one_div,
    Real.log_inv, mulRandicScaling]
  ring

/-- Exact normalized log multiplicative harmonic index on a `d`-regular graph (`d ≥ 1`). -/
theorem IsRegularOfDegree.log_mulHarmonicIndex_div_card {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hreg : G.IsRegularOfDegree d) :
    Real.log (mulHarmonicIndex G) / (Fintype.card V : ℝ) = mulHarmonicScaling (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [mulHarmonicIndex_def, hreg.edgeDegreeProd_eq, Real.log_pow, mul_div_right_comm,
    regular_card_edgeFinset_div_card hreg,
    show (2 : ℝ) / ((d : ℝ) + (d : ℝ)) = (d : ℝ)⁻¹ by field_simp [hd_pos.ne']; ring,
    Real.log_inv, mulHarmonicScaling]
  ring

/-- Exact normalized log multiplicative sum-connectivity index on a `d`-regular graph (`d ≥ 1`). -/
theorem IsRegularOfDegree.log_mulSumConnectivityIndex_div_card {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hreg : G.IsRegularOfDegree d) :
    Real.log (mulSumConnectivityIndex G) / (Fintype.card V : ℝ) =
      mulSumConnectivityScaling (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [mulSumConnectivityIndex_def, hreg.edgeDegreeProd_eq, Real.log_pow, mul_div_right_comm,
    regular_card_edgeFinset_div_card hreg, ← two_mul, one_div, Real.log_inv,
    Real.log_sqrt (by positivity), Real.log_mul (by norm_num) hd_pos.ne',
    mulSumConnectivityScaling]
  ring

/-- Exact normalized log multiplicative inverse degree index on a `d`-regular graph (`d ≥ 1`). -/
theorem IsRegularOfDegree.log_mulInverseDegreeIndex_div_card {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hreg : G.IsRegularOfDegree d) :
    Real.log (mulInverseDegreeIndex G) / (Fintype.card V : ℝ) =
      mulInverseDegreeScaling (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [mulInverseDegreeIndex_def, hreg.edgeDegreeProd_eq, Real.log_pow, mul_div_right_comm,
    regular_card_edgeFinset_div_card hreg,
    show 1 / (d : ℝ) ^ 2 + 1 / (d : ℝ) ^ 2 = 2 * ((d : ℝ) ^ 2)⁻¹ by ring,
    Real.log_mul (by norm_num) (inv_ne_zero (pow_ne_zero 2 hd_pos.ne')),
    Real.log_inv, Real.log_pow, Nat.cast_ofNat, mulInverseDegreeScaling]
  ring

/-- Exact vanishing of the normalized log multiplicative geometric-arithmetic index on any
`d`-regular graph (`d ≥ 1`). -/
theorem IsRegularOfDegree.log_mulGeometricArithmeticIndex_div_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hreg : G.IsRegularOfDegree d) :
    Real.log (mulGeometricArithmeticIndex G) / (Fintype.card V : ℝ) =
      mulGeometricArithmeticScaling (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [mulGeometricArithmeticIndex_def, hreg.edgeDegreeProd_eq, ← sq, Real.sqrt_sq hd_pos.le,
    show 2 * (d : ℝ) / ((d : ℝ) + (d : ℝ)) = 1 by field_simp [hd_pos.ne']; ring,
    one_pow, Real.log_one, zero_div, mulGeometricArithmeticScaling]

end DenseLimitScaling

section ErdosRenyi

private lemma integral_finset_sum_finite {α ι : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure α} [IsFiniteMeasure μ] (s : Finset ι)
    (f : ι → α → ℝ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hEq : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hEq, integral_add Integrable.of_finite Integrable.of_finite, ih, Finset.sum_insert ha]

/-- Expected average degree $\langle d \rangle = (n - 1) p$ in the Erdős–Rényi model
$G_{\mathrm{ER}}(n, p)$. -/
def erExpectedDegree (n : ℕ) (p : ℝ) : ℝ := ((n : ℝ) - 1) * p

/-- Definitional unfolding of `erExpectedDegree`. -/
theorem erExpectedDegree_def (n : ℕ) (p : ℝ) :
    erExpectedDegree n p = ((n : ℝ) - 1) * p := rfl

/-- Exact expected vertex degree $\mathbb{E}_{G \sim G(V, p)}[d_u(G)] = (|V| - 1) p$. -/
theorem integral_erdosRenyiMeasure_degree {V : Type*} [Fintype V] (p : I) (u : V) :
    ∫ G : SimpleGraph V, (let := Classical.decRel G.Adj; (G.degree u : ℝ))
      ∂(erdosRenyiMeasure V p) = erExpectedDegree (Fintype.card V) (p : ℝ) := by
  classical
  have htop : (SimpleGraph.instMeasurableSpace : MeasurableSpace (SimpleGraph V)) = ⊤ :=
    SimpleGraph.measurableSpace_simpleGraph_eq_top V
  have hsing : MeasurableSingletonClass (SimpleGraph V) :=
    ⟨fun _ ↦ by change MeasurableSpace.MeasurableSet' _ _; rw [htop]; trivial⟩
  have hadj_prob : ∀ v ∈ Finset.univ.erase u,
      ∫ G : SimpleGraph V, (if G.Adj u v then (1 : ℝ) else 0) ∂(erdosRenyiMeasure V p) =
        (p : ℝ) := by
    intro v hv
    have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
    let S : Finset V := {u, v}
    have hS_card : S.card = 2 := Finset.card_pair huv
    have hset : {G : SimpleGraph V | G.Adj u v} =
        {G : SimpleGraph V | G.IsClique (S : Set V)} := by
      ext G
      simp [S, huv]
    have hind : (fun G : SimpleGraph V ↦ if G.Adj u v then (1 : ℝ) else 0) =
        {G : SimpleGraph V | G.Adj u v}.indicator 1 := by
      ext G; simp [Set.indicator]
    have hmeas : MeasurableSet {G : SimpleGraph V | G.Adj u v} := by
      change MeasurableSpace.MeasurableSet' _ _
      rw [htop]
      trivial
    rw [hind, integral_indicator_one hmeas]
    change (erdosRenyiMeasure V p).real {G : SimpleGraph V | G.Adj u v} = (p : ℝ)
    rw [hset, erdosRenyiMeasure_real_isClique V p S, hS_card]
    norm_num
  have hdeg_sum : ∀ G : SimpleGraph V,
      (let := Classical.decRel G.Adj; (G.degree u : ℝ)) =
        ∑ v ∈ Finset.univ.erase u, if G.Adj u v then (1 : ℝ) else 0 := by
    intro G
    let := Classical.decRel G.Adj
    dsimp only
    rw [← G.card_neighborFinset_eq_degree]
    have hfilt : G.neighborFinset u = (Finset.univ.erase u).filter (fun v ↦ G.Adj u v) := by
      ext v
      simp only [mem_neighborFinset, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
        and_true]
      exact ⟨fun h ↦ ⟨G.ne_of_adj h.symm, h⟩, fun h ↦ h.2⟩
    rw [hfilt, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hdeg_sum]
  rw [integral_finset_sum_finite]
  rw [Finset.sum_congr rfl hadj_prob, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, nsmul_eq_mul]
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  rw [Nat.cast_sub hpos, Nat.cast_one, erExpectedDegree]

/-- Exact expected edge count
$\mathbb{E}_{G \sim G(V, p)}[|E(G)|] = |V| \langle d \rangle / 2$. -/
theorem integral_erdosRenyiMeasure_card_edgeFinset {V : Type*} [Fintype V] (p : I) :
    ∫ G : SimpleGraph V, (let := Classical.decRel G.Adj; (#G.edgeFinset : ℝ))
      ∂(erdosRenyiMeasure V p) =
      (Fintype.card V : ℝ) * erExpectedDegree (Fintype.card V) (p : ℝ) / 2 := by
  classical
  have htop : (SimpleGraph.instMeasurableSpace : MeasurableSpace (SimpleGraph V)) = ⊤ :=
    SimpleGraph.measurableSpace_simpleGraph_eq_top V
  have hsing : MeasurableSingletonClass (SimpleGraph V) :=
    ⟨fun _ ↦ by change MeasurableSpace.MeasurableSet' _ _; rw [htop]; trivial⟩
  have hhand : ∀ G : SimpleGraph V,
      (let := Classical.decRel G.Adj; (#G.edgeFinset : ℝ)) =
        (∑ u : V, (let := Classical.decRel G.Adj; (G.degree u : ℝ))) / 2 := by
    intro G
    let := Classical.decRel G.Adj
    dsimp only
    have h := G.sum_degrees_eq_twice_card_edges
    have hr : ∑ u : V, (G.degree u : ℝ) = 2 * (#G.edgeFinset : ℝ) := by exact_mod_cast h
    linarith
  simp_rw [hhand, div_eq_inv_mul]
  rw [integral_const_mul, integral_finset_sum_finite]
  simp_rw [integral_erdosRenyiMeasure_degree p]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end ErdosRenyi

section RandomGeometric

/-- Pairwise connection probability $g(r)$ for two independent uniform points in $[0, 1]^2$
within Euclidean distance $r \in [0, \sqrt{2}]$ (Estrada–Sheerin formula, Eq. `\ref{g(r)}`). -/
noncomputable def rgConnectionProb (r : ℝ) : ℝ :=
  if r ≤ 1 then
    r ^ 2 * (Real.pi - (8 / 3) * r + (1 / 2) * r ^ 2)
  else
    (1 / 3) - 2 * r ^ 2 * (1 - Real.arcsin (1 / r) + Real.arccos (1 / r)) +
      (4 / 3) * (2 * r ^ 2 + 1) * Real.sqrt (r ^ 2 - 1) - (1 / 2) * r ^ 4

/-- Expected average degree $\langle d \rangle = (n - 1) g(r)$ in a random geometric graph
$G_{\mathrm{RG}}(n, r)$ on $[0, 1]^2$. -/
noncomputable def rgExpectedDegree (n : ℕ) (r : ℝ) : ℝ :=
  ((n : ℝ) - 1) * rgConnectionProb r

@[simp]
theorem rgConnectionProb_zero : rgConnectionProb 0 = 0 := by
  simp [rgConnectionProb]

theorem rgConnectionProb_one : rgConnectionProb 1 = Real.pi - 13 / 6 := by
  simp only [rgConnectionProb, le_refl, ↓reduceIte]
  ring

theorem rgConnectionProb_sqrt_two : rgConnectionProb (Real.sqrt 2) = 1 := by
  have hnotle : ¬ Real.sqrt 2 ≤ 1 := by
    intro h
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg 2) h 2
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
    norm_num at hsq
  simp only [rgConnectionProb, hnotle, ↓reduceIte]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hpow4 : Real.sqrt 2 ^ 4 = 4 := by
    calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
      _ = 4 := by rw [hsq2]; norm_num
  have hinv : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    rw [div_eq_div_iff (Real.sqrt_ne_zero'.mpr (by norm_num)) (by norm_num)]
    linarith [hsq2]
  have harcsin : Real.arcsin (1 / Real.sqrt 2) = Real.pi / 4 := by
    rw [hinv, ← Real.sin_pi_div_four,
      Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have harccos : Real.arccos (1 / Real.sqrt 2) = Real.pi / 4 := by
    rw [hinv, ← Real.cos_pi_div_four,
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  rw [hsq2, hpow4, harcsin, harccos]
  norm_num

/-- Continuity of the random geometric connection probability $g(r)$ on $[0, \sqrt{2}]$. -/
theorem continuousOn_rgConnectionProb : ContinuousOn rgConnectionProb (Icc 0 (Real.sqrt 2)) := by
  have h1 : ContinuousOn (fun r : ℝ ↦ r ^ 2 * (Real.pi - (8 / 3) * r + (1 / 2) * r ^ 2))
      (Icc 0 1) := by fun_prop
  have h2 : ContinuousOn (fun r : ℝ ↦
      (1 / 3) - 2 * r ^ 2 * (1 - Real.arcsin (1 / r) + Real.arccos (1 / r)) +
        (4 / 3) * (2 * r ^ 2 + 1) * Real.sqrt (r ^ 2 - 1) - (1 / 2) * r ^ 4)
      (Icc 1 (Real.sqrt 2)) := by
    have hne : ∀ r ∈ Icc (1 : ℝ) (Real.sqrt 2), r ≠ 0 := fun r hr ↦ by linarith [hr.1]
    fun_prop (disch := assumption)
  have h1_rg : ContinuousOn rgConnectionProb (Icc 0 1) :=
    h1.congr fun r hr ↦ by simp [rgConnectionProb, hr.2]
  have h2_rg : ContinuousOn rgConnectionProb (Icc 1 (Real.sqrt 2)) := by
    refine h2.congr fun r hr ↦ ?_
    rcases hr.1.eq_or_lt with rfl | hgt
    · simp [rgConnectionProb]
      ring
    · simp [rgConnectionProb, not_le.mpr hgt]
  have hunion : Icc (0 : ℝ) 1 ∪ Icc 1 (Real.sqrt 2) = Icc 0 (Real.sqrt 2) :=
    Icc_union_Icc_eq_Icc zero_le_one (Real.one_le_sqrt.mpr (by norm_num))
  have hglue := h1_rg.union_of_isClosed h2_rg isClosed_Icc isClosed_Icc
  rwa [hunion] at hglue

end RandomGeometric

section BipartiteRandom

/-- Expected degree $\langle d_1 \rangle = n_2 p$ of a vertex in part 1 of
$G_{\mathrm{BR}}(n_1, n_2, p)$. -/
def bipartiteExpectedDegreeLeft (_n₁ n₂ : ℕ) (p : ℝ) : ℝ := (n₂ : ℝ) * p

/-- Expected degree $\langle d_2 \rangle = n_1 p$ of a vertex in part 2 of
$G_{\mathrm{BR}}(n_1, n_2, p)$. -/
def bipartiteExpectedDegreeRight (n₁ _n₂ : ℕ) (p : ℝ) : ℝ := (n₁ : ℝ) * p

/-- Expected edge count identity $|E(G_{\mathrm{BR}})| = n_1 n_2 p = n_1 \langle d_1 \rangle =
n_2 \langle d_2 \rangle$ (`multiplicative_v5.tex`, line 953). -/
theorem bipartiteExpectedEdges_eq (n₁ n₂ : ℕ) (p : ℝ) :
    (n₁ : ℝ) * bipartiteExpectedDegreeLeft n₁ n₂ p =
        (n₂ : ℝ) * bipartiteExpectedDegreeRight n₁ n₂ p ∧
      (n₁ : ℝ) * bipartiteExpectedDegreeLeft n₁ n₂ p = (n₁ : ℝ) * (n₂ : ℝ) * p := by
  simp only [bipartiteExpectedDegreeLeft, bipartiteExpectedDegreeRight]
  exact ⟨by ring, by ring⟩

/-- Dense-limit bipartite scaling function for $\Pi_2$: $d_1 \ln(d_1 d_2)$. -/
noncomputable def mulSecondZagrebBipartiteScaling (d₁ d₂ : ℝ) : ℝ := d₁ * Real.log (d₁ * d₂)

/-- Dense-limit bipartite scaling function for $\Pi_1^*$: $d_1 \ln(d_1 + d_2)$. -/
noncomputable def mulFirstZagrebStarBipartiteScaling (d₁ d₂ : ℝ) : ℝ := d₁ * Real.log (d₁ + d₂)

/-- Dense-limit bipartite scaling function for $R_\Pi$: $-\frac{1}{2} d_1 \ln(d_1 d_2)$. -/
noncomputable def mulRandicBipartiteScaling (d₁ d₂ : ℝ) : ℝ := -(1 / 2) * d₁ * Real.log (d₁ * d₂)

/-- Dense-limit bipartite scaling function for $H_\Pi$: $d_1 (\ln 2 - \ln(d_1 + d_2))$. -/
noncomputable def mulHarmonicBipartiteScaling (d₁ d₂ : ℝ) : ℝ :=
  d₁ * (Real.log 2 - Real.log (d₁ + d₂))

/-- Dense-limit bipartite scaling function for $\chi_\Pi$: $-\frac{1}{2} d_1 \ln(d_1 + d_2)$. -/
noncomputable def mulSumConnectivityBipartiteScaling (d₁ d₂ : ℝ) : ℝ :=
  -(1 / 2) * d₁ * Real.log (d₁ + d₂)

/-- Dense-limit bipartite scaling function for $ID_\Pi$: $d_1 \ln(1/d_1^2 + 1/d_2^2)$. -/
noncomputable def mulInverseDegreeBipartiteScaling (d₁ d₂ : ℝ) : ℝ :=
  d₁ * Real.log (1 / d₁ ^ 2 + 1 / d₂ ^ 2)

private lemma biregular_edgeDegreeProd_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r s : ℕ} (hb : G.IsBiregularOfDegrees r s) {F : ℕ → ℕ → ℝ}
    (hF : ∀ x y, F x y = F y x) :
    G.edgeDegreeProd F hF = (F r s) ^ (#G.edgeFinset) := by
  rw [SimpleGraph.edgeDegreeProd_def, SimpleGraph.edgeWeightProd_def]
  refine Finset.prod_eq_pow_card fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    rcases hb.2 (G.mem_edgeFinset.mp he) with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · simp [hu, hv]
    · simp [hu, hv, hF]

/-- Exact normalized log $\Pi_2$ on the complete bipartite graph $K_{n_1, n_2}$
(`1 ≤ n₁`, `1 ≤ n₂`), realizing Eq. (`\ref{P2ofGBR}`). -/
theorem log_mulSecondZagrebIndex_completeBipartiteGraph {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    (let := Classical.decRel (completeBipartiteGraph (Fin n₁) (Fin n₂)).Adj;
      Real.log (completeBipartiteGraph (Fin n₁) (Fin n₂)).mulSecondZagrebIndex / (n₁ : ℝ)) =
      mulSecondZagrebBipartiteScaling (n₂ : ℝ) (n₁ : ℝ) := by
  let := Classical.decRel (completeBipartiteGraph (Fin n₁) (Fin n₂)).Adj
  dsimp only
  have hb := isBiregularOfDegrees_completeBipartiteGraph n₁ n₂
  have hd₁ : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr hn₂
  have hd₂ : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hn₁
  rw [mulSecondZagrebIndex_def, biregular_edgeDegreeProd_eq hb _,
    card_edgeFinset_completeBipartiteGraph, Real.log_pow, Nat.cast_mul, mul_div_right_comm,
    mul_div_cancel_left₀ _ hd₂.ne', mul_comm (n₁ : ℝ) (n₂ : ℝ), mulSecondZagrebBipartiteScaling]

/-- Exact normalized log $\Pi_1^*$ on the complete bipartite graph $K_{n_1, n_2}$
(`1 ≤ n₁`), realizing Eq. (`\ref{P1*ofGBR}`). -/
theorem log_mulFirstZagrebStarIndex_completeBipartiteGraph {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) :
    (let := Classical.decRel (completeBipartiteGraph (Fin n₁) (Fin n₂)).Adj;
      Real.log (completeBipartiteGraph (Fin n₁) (Fin n₂)).mulFirstZagrebIndex / (n₁ : ℝ)) =
      mulFirstZagrebStarBipartiteScaling (n₂ : ℝ) (n₁ : ℝ) := by
  let := Classical.decRel (completeBipartiteGraph (Fin n₁) (Fin n₂)).Adj
  dsimp only
  have hb := isBiregularOfDegrees_completeBipartiteGraph n₁ n₂
  have hd₂ : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hn₁
  rw [mulFirstZagrebIndex_def, biregular_edgeDegreeProd_eq hb _,
    card_edgeFinset_completeBipartiteGraph, Real.log_pow, Nat.cast_mul, mul_div_right_comm,
    mul_div_cancel_left₀ _ hd₂.ne', add_comm (n₁ : ℝ) (n₂ : ℝ),
    mulFirstZagrebStarBipartiteScaling]

/-- Exact normalized log $R_\Pi$ on the complete bipartite graph $K_{n_1, n_2}$
(`1 ≤ n₁`, `1 ≤ n₂`), realizing Eq. (`\ref{mRofGBR}`). -/
theorem log_mulRandicIndex_completeBipartiteGraph {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    (let := Classical.decRel (completeBipartiteGraph (Fin n₁) (Fin n₂)).Adj;
      Real.log (mulRandicIndex (completeBipartiteGraph (Fin n₁) (Fin n₂))) / (n₁ : ℝ)) =
      mulRandicBipartiteScaling (n₂ : ℝ) (n₁ : ℝ) := by
  let := Classical.decRel (completeBipartiteGraph (Fin n₁) (Fin n₂)).Adj
  dsimp only
  have hb := isBiregularOfDegrees_completeBipartiteGraph n₁ n₂
  have hd₁ : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr hn₂
  have hd₂ : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hn₁
  rw [mulRandicIndex_def, biregular_edgeDegreeProd_eq hb _,
    card_edgeFinset_completeBipartiteGraph, Real.log_pow, Nat.cast_mul, mul_div_right_comm,
    mul_div_cancel_left₀ _ hd₂.ne', one_div, Real.log_inv, Real.log_sqrt (by positivity),
    mul_comm (n₁ : ℝ) (n₂ : ℝ), mulRandicBipartiteScaling]
  ring

/-- Exact normalized log $H_\Pi$ on the complete bipartite graph $K_{n_1, n_2}$
(`1 ≤ n₁`, `1 ≤ n₂`), realizing Eq. (`\ref{mHofGBR}`). -/
theorem log_mulHarmonicIndex_completeBipartiteGraph {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    (let := Classical.decRel (completeBipartiteGraph (Fin n₁) (Fin n₂)).Adj;
      Real.log (mulHarmonicIndex (completeBipartiteGraph (Fin n₁) (Fin n₂))) / (n₁ : ℝ)) =
      mulHarmonicBipartiteScaling (n₂ : ℝ) (n₁ : ℝ) := by
  let := Classical.decRel (completeBipartiteGraph (Fin n₁) (Fin n₂)).Adj
  dsimp only
  have hb := isBiregularOfDegrees_completeBipartiteGraph n₁ n₂
  have hd₁ : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr hn₂
  have hd₂ : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hn₁
  rw [mulHarmonicIndex_def, biregular_edgeDegreeProd_eq hb _,
    card_edgeFinset_completeBipartiteGraph, Real.log_pow, Nat.cast_mul, mul_div_right_comm,
    mul_div_cancel_left₀ _ hd₂.ne', Real.log_div (by norm_num) (by positivity),
    add_comm (n₁ : ℝ) (n₂ : ℝ), mulHarmonicBipartiteScaling]

/-- Exact normalized log $\chi_\Pi$ on the complete bipartite graph $K_{n_1, n_2}$
(`1 ≤ n₁`, `1 ≤ n₂`), realizing Eq. (`\ref{mXofGBR}`). -/
theorem log_mulSumConnectivityIndex_completeBipartiteGraph {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    (let := Classical.decRel (completeBipartiteGraph (Fin n₁) (Fin n₂)).Adj;
      Real.log (mulSumConnectivityIndex (completeBipartiteGraph (Fin n₁) (Fin n₂))) / (n₁ : ℝ)) =
      mulSumConnectivityBipartiteScaling (n₂ : ℝ) (n₁ : ℝ) := by
  let := Classical.decRel (completeBipartiteGraph (Fin n₁) (Fin n₂)).Adj
  dsimp only
  have hb := isBiregularOfDegrees_completeBipartiteGraph n₁ n₂
  have hd₁ : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr hn₂
  have hd₂ : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hn₁
  rw [mulSumConnectivityIndex_def, biregular_edgeDegreeProd_eq hb _,
    card_edgeFinset_completeBipartiteGraph, Real.log_pow, Nat.cast_mul, mul_div_right_comm,
    mul_div_cancel_left₀ _ hd₂.ne', one_div, Real.log_inv, Real.log_sqrt (by positivity),
    add_comm (n₁ : ℝ) (n₂ : ℝ), mulSumConnectivityBipartiteScaling]
  ring

/-- Exact normalized log $ID_\Pi$ on the complete bipartite graph $K_{n_1, n_2}$
(`1 ≤ n₁`), realizing Eq. (`\ref{mIDofGBR}`). -/
theorem log_mulInverseDegreeIndex_completeBipartiteGraph {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) :
    (let := Classical.decRel (completeBipartiteGraph (Fin n₁) (Fin n₂)).Adj;
      Real.log (mulInverseDegreeIndex (completeBipartiteGraph (Fin n₁) (Fin n₂))) / (n₁ : ℝ)) =
      mulInverseDegreeBipartiteScaling (n₂ : ℝ) (n₁ : ℝ) := by
  let := Classical.decRel (completeBipartiteGraph (Fin n₁) (Fin n₂)).Adj
  dsimp only
  have hb := isBiregularOfDegrees_completeBipartiteGraph n₁ n₂
  have hd₂ : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hn₁
  rw [mulInverseDegreeIndex_def, biregular_edgeDegreeProd_eq hb _,
    card_edgeFinset_completeBipartiteGraph, Real.log_pow, Nat.cast_mul, mul_div_right_comm,
    mul_div_cancel_left₀ _ hd₂.ne', add_comm (1 / (n₁ : ℝ) ^ 2) (1 / (n₂ : ℝ) ^ 2),
    mulInverseDegreeBipartiteScaling]

/-- **Equal-size bipartite scaling universality (`\ref{P2ofGBR}`–`\ref{mIDofGBR}` =
`\ref{P2ofGER}`–`\ref{mIDofGER}` and Eq. `\ref{fofk}`)**: when $n_1 = n_2 = n/2$ and
$\langle d_1 \rangle = \langle d_2 \rangle = d > 0$, dividing the bipartite scaling functions by
$2$ (since $n = 2 n_1$) reproduces the Erdős–Rényi / random geometric scaling functions of
$d$ identically. -/
theorem bipartite_equal_size_scaling_universality {d : ℝ} (hd : 0 < d) :
    mulSecondZagrebBipartiteScaling d d / 2 = mulSecondZagrebScaling d ∧
      mulFirstZagrebStarBipartiteScaling d d / 2 = mulFirstZagrebStarScaling d ∧
      mulRandicBipartiteScaling d d / 2 = mulRandicScaling d ∧
      mulHarmonicBipartiteScaling d d / 2 = mulHarmonicScaling d ∧
      mulSumConnectivityBipartiteScaling d d / 2 = mulSumConnectivityScaling d ∧
      mulInverseDegreeBipartiteScaling d d / 2 = mulInverseDegreeScaling d := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [mulSecondZagrebBipartiteScaling, mulSecondZagrebScaling, ← sq, Real.log_pow,
      Nat.cast_ofNat]
    ring
  · simp only [mulFirstZagrebStarBipartiteScaling, mulFirstZagrebStarScaling, ← two_mul]
    ring
  · simp only [mulRandicBipartiteScaling, mulRandicScaling, ← sq, Real.log_pow, Nat.cast_ofNat]
    ring
  · simp only [mulHarmonicBipartiteScaling, mulHarmonicScaling, ← two_mul,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hd.ne']
    ring
  · simp only [mulSumConnectivityBipartiteScaling, mulSumConnectivityScaling, ← two_mul,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hd.ne']
    ring
  · simp only [mulInverseDegreeBipartiteScaling, mulInverseDegreeScaling,
      show 1 / d ^ 2 + 1 / d ^ 2 = 2 * (d ^ 2)⁻¹ by ring,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (inv_ne_zero (pow_ne_zero 2 hd.ne')),
      Real.log_inv, Real.log_pow, Nat.cast_ofNat]
    ring

end BipartiteRandom

end Papers.arxiv_2306_02511
