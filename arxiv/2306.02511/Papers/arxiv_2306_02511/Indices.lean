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

public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import PaperLib.Combinatorics.TopologicalIndex.Randic

/-!
# Degree-Based Additive and Multiplicative Topological Indices

Formalization of the general vertex-based and edge-based additive and multiplicative topological
indices, their exponential-logarithm identities, and the classical additive and multiplicative
indices on finite simple graphs `G : SimpleGraph V`.

## Main declarations

- `Papers.«arxiv-2306.02511».vertexDegreeSum`, `Papers.«arxiv-2306.02511».vertexDegreeProd`,
  `Papers.«arxiv-2306.02511».vertexDegreeProd_eq_exp_vertexDegreeSum_log`,
  `Papers.«arxiv-2306.02511».edgeDegreeProd_eq_exp_edgeDegreeSum_log`,
  `Papers.«arxiv-2306.02511».log_vertexDegreeProd`.
- `Papers.«arxiv-2306.02511».harmonicIndex`, `Papers.«arxiv-2306.02511».sumConnectivityIndex`,
  `Papers.«arxiv-2306.02511».inverseDegreeIndex`,
  `Papers.«arxiv-2306.02511».inverseDegreeIndex_eq_edgeDegreeSum`.
- `Papers.«arxiv-2306.02511».narumiKatayamaIndex`,
  `Papers.«arxiv-2306.02511».mulFirstZagrebVertexIndex`,
  `Papers.«arxiv-2306.02511».mulRandicIndex`, `Papers.«arxiv-2306.02511».mulHarmonicIndex`,
  `Papers.«arxiv-2306.02511».mulSumConnectivityIndex`,
  `Papers.«arxiv-2306.02511».mulInverseDegreeIndex`,
  `Papers.«arxiv-2306.02511».mulGeometricArithmeticIndex`.

## Source correspondence

Corresponds to `multiplicative_v5.tex` (`arXiv:2306.02511v5`):
- `\label{TI}`, `\label{MTI}` (Section 1): `vertexDegreeSum`, `vertexDegreeProd`, and
  `SimpleGraph.edgeDegreeSum`, `SimpleGraph.edgeDegreeProd`.
- `\label{M1}`–`\label{ID}` (Section 1): `SimpleGraph.firstZagrebIndex`,
  `SimpleGraph.secondZagrebIndex`, `SimpleGraph.randicIndex`, `harmonicIndex`,
  `sumConnectivityIndex`, `inverseDegreeIndex`, and `inverseDegreeIndex_eq_edgeDegreeSum`.
- `\label{NK}`–`\label{mID}` (Section 1) and `\label{Conclusions}` (Section 4):
  `narumiKatayamaIndex`, `mulFirstZagrebVertexIndex`, `SimpleGraph.mulSecondZagrebIndex`,
  `SimpleGraph.mulFirstZagrebIndex`, `mulRandicIndex`, `mulHarmonicIndex`,
  `mulSumConnectivityIndex`, `mulInverseDegreeIndex`, and `mulGeometricArithmeticIndex`.
- Exponential-logarithm identities (Section 2, lines 343–356):
  `vertexDegreeProd_eq_exp_vertexDegreeSum_log`, `edgeDegreeProd_eq_exp_edgeDegreeSum_log`,
  `log_vertexDegreeProd`, and `SimpleGraph.log_edgeDegreeProd`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2306_02511

section GeneralIndices

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **vertex-based additive topological index**
$X_{\Sigma, F_V}(G) = \sum_{u \in V(G)} F_V(d_u)$ for `F : ℕ → ℝ`. -/
def vertexDegreeSum (F : ℕ → ℝ) : ℝ :=
  ∑ u : V, F (G.degree u)

/-- Definitional unfolding of `vertexDegreeSum`. -/
theorem vertexDegreeSum_def (F : ℕ → ℝ) :
    vertexDegreeSum G F = ∑ u : V, F (G.degree u) := rfl

/-- The **vertex-based multiplicative topological index**
$X_{\Pi, F_V}(G) = \prod_{u \in V(G)} F_V(d_u)$ for `F : ℕ → ℝ`. -/
def vertexDegreeProd (F : ℕ → ℝ) : ℝ :=
  ∏ u : V, F (G.degree u)

/-- Definitional unfolding of `vertexDegreeProd`. -/
theorem vertexDegreeProd_def (F : ℕ → ℝ) :
    vertexDegreeProd G F = ∏ u : V, F (G.degree u) := rfl

@[simp]
theorem vertexDegreeSum_const (c : ℝ) :
    vertexDegreeSum G (fun _ ↦ c) = (Fintype.card V : ℝ) * c := by
  simp [vertexDegreeSum_def]

@[simp]
theorem vertexDegreeProd_const (c : ℝ) :
    vertexDegreeProd G (fun _ ↦ c) = c ^ Fintype.card V := by
  simp [vertexDegreeProd_def]

theorem vertexDegreeProd_pos {F : ℕ → ℝ} (hpos : ∀ u : V, 0 < F (G.degree u)) :
    0 < vertexDegreeProd G F :=
  Finset.prod_pos fun u _ ↦ hpos u

theorem vertexDegreeProd_nonneg {F : ℕ → ℝ} (hnn : ∀ u : V, 0 ≤ F (G.degree u)) :
    0 ≤ vertexDegreeProd G F :=
  Finset.prod_nonneg fun u _ ↦ hnn u

/-- Logarithmic bridge $\ln X_{\Pi, F_V}(G) = X_{\Sigma, \ln F_V}(G)$ for vertex-positive
functions `F`. -/
theorem log_vertexDegreeProd {F : ℕ → ℝ} (hpos : ∀ u : V, 0 < F (G.degree u)) :
    Real.log (vertexDegreeProd G F) = vertexDegreeSum G (fun d ↦ Real.log (F d)) := by
  rw [vertexDegreeProd_def, vertexDegreeSum_def,
    Real.log_prod fun u _ ↦ (hpos u).ne']

/-- Exponential identity $X_{\Pi, F_V}(G) = \exp(X_{\Sigma, \ln F_V}(G))$ for vertex-positive
functions `F`. -/
theorem vertexDegreeProd_eq_exp_vertexDegreeSum_log {F : ℕ → ℝ}
    (hpos : ∀ u : V, 0 < F (G.degree u)) :
    vertexDegreeProd G F = Real.exp (vertexDegreeSum G (fun d ↦ Real.log (F d))) := by
  rw [← log_vertexDegreeProd G hpos, Real.exp_log (vertexDegreeProd_pos G hpos)]

/-- Exponential identity $X_{\Pi, F_E}(G) = \exp(X_{\Sigma, \ln F_E}(G))$ for edge-positive
symmetric functions `F`. -/
theorem edgeDegreeProd_eq_exp_edgeDegreeSum_log {F : ℕ → ℕ → ℝ}
    (hF : ∀ x y, F x y = F y x) (hpos : ∀ u v, G.Adj u v → 0 < F (G.degree u) (G.degree v)) :
    G.edgeDegreeProd F hF =
      Real.exp (G.edgeDegreeSum (fun x y ↦ Real.log (F x y)) (fun x y ↦ by rw [hF])) := by
  rw [← G.log_edgeDegreeProd hF hpos, Real.exp_log (G.edgeDegreeProd_pos hF hpos)]

end GeneralIndices

section ClassicalAdditiveIndices

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **harmonic index** $H(G) = \sum_{uv \in E(G)} \frac{2}{d_u + d_v}$. -/
noncomputable def harmonicIndex : ℝ :=
  G.edgeDegreeSum (fun x y ↦ 2 / ((x : ℝ) + (y : ℝ))) (fun _ _ ↦ by rw [add_comm])

/-- Definitional unfolding of `harmonicIndex`. -/
theorem harmonicIndex_def :
    harmonicIndex G =
      G.edgeDegreeSum (fun x y ↦ 2 / ((x : ℝ) + (y : ℝ))) (fun _ _ ↦ by rw [add_comm]) := rfl

/-- The **sum-connectivity index** $\chi(G) = \sum_{uv \in E(G)} \frac{1}{\sqrt{d_u + d_v}}$. -/
noncomputable def sumConnectivityIndex : ℝ :=
  G.edgeDegreeSum (fun x y ↦ 1 / Real.sqrt ((x : ℝ) + (y : ℝ))) (fun _ _ ↦ by rw [add_comm])

/-- Definitional unfolding of `sumConnectivityIndex`. -/
theorem sumConnectivityIndex_def :
    sumConnectivityIndex G =
      G.edgeDegreeSum (fun x y ↦ 1 / Real.sqrt ((x : ℝ) + (y : ℝ))) (fun _ _ ↦ by rw [add_comm]) :=
  rfl

/-- The **inverse degree index** $ID(G) = \sum_{u \in V(G)} \frac{1}{d_u}$ (with `1 / 0 = 0` for
isolated vertices). -/
noncomputable def inverseDegreeIndex : ℝ :=
  vertexDegreeSum G (fun d ↦ 1 / (d : ℝ))

/-- Definitional unfolding of `inverseDegreeIndex`. -/
theorem inverseDegreeIndex_def :
    inverseDegreeIndex G = vertexDegreeSum G (fun d ↦ 1 / (d : ℝ)) := rfl

/-- Edge-sum identity for the inverse degree index:
$ID(G) = \sum_{uv \in E(G)} \left(\frac{1}{d_u^2} + \frac{1}{d_v^2}\right)$. -/
theorem inverseDegreeIndex_eq_edgeDegreeSum :
    inverseDegreeIndex G =
      G.edgeDegreeSum (fun x y ↦ 1 / (x : ℝ) ^ 2 + 1 / (y : ℝ) ^ 2)
        (fun _ _ ↦ add_comm _ _) := by
  rw [inverseDegreeIndex_def, vertexDegreeSum_def,
    G.edgeDegreeSum_add_eq_sum_degree_mul (fun d ↦ 1 / (d : ℝ) ^ 2)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rcases Nat.eq_zero_or_pos (G.degree u) with hd | hd
  · simp [hd]
  · have hpos : (G.degree u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    field_simp [hpos]

end ClassicalAdditiveIndices

section MultiplicativeIndices

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma adj_degree_pos {u v : V} (h : G.Adj u v) :
    (0 : ℝ) < (G.degree u : ℝ) ∧ (0 : ℝ) < (G.degree v : ℝ) := by
  have hu : 1 ≤ G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.one_le_card.mpr ⟨v, (G.mem_neighborFinset u v).mpr h⟩
  have hv : 1 ≤ G.degree v := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.one_le_card.mpr ⟨u, (G.mem_neighborFinset v u).mpr h.symm⟩
  exact ⟨by exact_mod_cast hu, by exact_mod_cast hv⟩

/-- The **Narumi–Katayama index** $NK(G) = \prod_{u \in V(G)} d_u$. -/
def narumiKatayamaIndex : ℝ :=
  vertexDegreeProd G (fun d ↦ (d : ℝ))

/-- Definitional unfolding of `narumiKatayamaIndex`. -/
theorem narumiKatayamaIndex_def :
    narumiKatayamaIndex G = vertexDegreeProd G (fun d ↦ (d : ℝ)) := rfl

/-- The **first multiplicative Zagreb index** $\Pi_1(G) = \prod_{u \in V(G)} d_u^2$. -/
def mulFirstZagrebVertexIndex : ℝ :=
  vertexDegreeProd G (fun d ↦ (d : ℝ) ^ 2)

/-- Definitional unfolding of `mulFirstZagrebVertexIndex`. -/
theorem mulFirstZagrebVertexIndex_def :
    mulFirstZagrebVertexIndex G = vertexDegreeProd G (fun d ↦ (d : ℝ) ^ 2) := rfl

/-- Exact square relation $\Pi_1(G) = NK(G)^2$. -/
theorem mulFirstZagrebVertexIndex_eq_narumiKatayamaIndex_sq :
    mulFirstZagrebVertexIndex G = narumiKatayamaIndex G ^ 2 := by
  simp [mulFirstZagrebVertexIndex_def, narumiKatayamaIndex_def, vertexDegreeProd_def,
    Finset.prod_pow]

/-- The **multiplicative Randić connectivity index**
$R_\Pi(G) = \prod_{uv \in E(G)} \frac{1}{\sqrt{d_u d_v}}$. -/
noncomputable def mulRandicIndex : ℝ :=
  G.edgeDegreeProd (fun x y ↦ 1 / Real.sqrt ((x : ℝ) * (y : ℝ)))
    (fun _ _ ↦ by rw [mul_comm])

/-- Definitional unfolding of `mulRandicIndex`. -/
theorem mulRandicIndex_def :
    mulRandicIndex G =
      G.edgeDegreeProd (fun x y ↦ 1 / Real.sqrt ((x : ℝ) * (y : ℝ)))
        (fun _ _ ↦ by rw [mul_comm]) := rfl

/-- The **multiplicative harmonic index**
$H_\Pi(G) = \prod_{uv \in E(G)} \frac{2}{d_u + d_v}$. -/
noncomputable def mulHarmonicIndex : ℝ :=
  G.edgeDegreeProd (fun x y ↦ 2 / ((x : ℝ) + (y : ℝ))) (fun _ _ ↦ by rw [add_comm])

/-- Definitional unfolding of `mulHarmonicIndex`. -/
theorem mulHarmonicIndex_def :
    mulHarmonicIndex G =
      G.edgeDegreeProd (fun x y ↦ 2 / ((x : ℝ) + (y : ℝ))) (fun _ _ ↦ by rw [add_comm]) := rfl

/-- The **multiplicative sum-connectivity index**
$\chi_\Pi(G) = \prod_{uv \in E(G)} \frac{1}{\sqrt{d_u + d_v}}$. -/
noncomputable def mulSumConnectivityIndex : ℝ :=
  G.edgeDegreeProd (fun x y ↦ 1 / Real.sqrt ((x : ℝ) + (y : ℝ))) (fun _ _ ↦ by rw [add_comm])

/-- Definitional unfolding of `mulSumConnectivityIndex`. -/
theorem mulSumConnectivityIndex_def :
    mulSumConnectivityIndex G =
      G.edgeDegreeProd (fun x y ↦ 1 / Real.sqrt ((x : ℝ) + (y : ℝ))) (fun _ _ ↦ by rw [add_comm]) :=
  rfl

/-- The **multiplicative inverse degree index**
$ID_\Pi(G) = \prod_{uv \in E(G)} \left(\frac{1}{d_u^2} + \frac{1}{d_v^2}\right)$. -/
noncomputable def mulInverseDegreeIndex : ℝ :=
  G.edgeDegreeProd (fun x y ↦ 1 / (x : ℝ) ^ 2 + 1 / (y : ℝ) ^ 2) (fun _ _ ↦ add_comm _ _)

/-- Definitional unfolding of `mulInverseDegreeIndex`. -/
theorem mulInverseDegreeIndex_def :
    mulInverseDegreeIndex G =
      G.edgeDegreeProd (fun x y ↦ 1 / (x : ℝ) ^ 2 + 1 / (y : ℝ) ^ 2) (fun _ _ ↦ add_comm _ _) :=
  rfl

/-- The **multiplicative geometric-arithmetic index**
$GA_\Pi(G) = \prod_{uv \in E(G)} \frac{2 \sqrt{d_u d_v}}{d_u + d_v}$. -/
noncomputable def mulGeometricArithmeticIndex : ℝ :=
  G.edgeDegreeProd (fun x y ↦ 2 * Real.sqrt ((x : ℝ) * (y : ℝ)) / ((x : ℝ) + (y : ℝ)))
    (fun x y ↦ by rw [mul_comm (x : ℝ), add_comm (x : ℝ)])

/-- Definitional unfolding of `mulGeometricArithmeticIndex`. -/
theorem mulGeometricArithmeticIndex_def :
    mulGeometricArithmeticIndex G =
      G.edgeDegreeProd (fun x y ↦ 2 * Real.sqrt ((x : ℝ) * (y : ℝ)) / ((x : ℝ) + (y : ℝ)))
        (fun x y ↦ by rw [mul_comm (x : ℝ), add_comm (x : ℝ)]) := rfl

theorem narumiKatayamaIndex_pos (hdeg : ∀ u : V, 0 < G.degree u) :
    0 < narumiKatayamaIndex G :=
  vertexDegreeProd_pos G fun u ↦ Nat.cast_pos.mpr (hdeg u)

theorem mulFirstZagrebVertexIndex_pos (hdeg : ∀ u : V, 0 < G.degree u) :
    0 < mulFirstZagrebVertexIndex G :=
  vertexDegreeProd_pos G fun u ↦ sq_pos_of_pos (Nat.cast_pos.mpr (hdeg u))

theorem mulRandicIndex_pos : 0 < mulRandicIndex G :=
  G.edgeDegreeProd_pos _ fun _ _ h ↦ by
    obtain ⟨hu, hv⟩ := adj_degree_pos G h
    positivity

theorem mulHarmonicIndex_pos : 0 < mulHarmonicIndex G :=
  G.edgeDegreeProd_pos _ fun _ _ h ↦ by
    obtain ⟨hu, hv⟩ := adj_degree_pos G h
    positivity

theorem mulSumConnectivityIndex_pos : 0 < mulSumConnectivityIndex G :=
  G.edgeDegreeProd_pos _ fun _ _ h ↦ by
    obtain ⟨hu, hv⟩ := adj_degree_pos G h
    positivity

theorem mulInverseDegreeIndex_pos : 0 < mulInverseDegreeIndex G :=
  G.edgeDegreeProd_pos _ fun _ _ h ↦ by
    obtain ⟨hu, hv⟩ := adj_degree_pos G h
    positivity

theorem mulGeometricArithmeticIndex_pos : 0 < mulGeometricArithmeticIndex G :=
  G.edgeDegreeProd_pos _ fun _ _ h ↦ by
    obtain ⟨hu, hv⟩ := adj_degree_pos G h
    positivity

/-- Logarithmic evaluation of `narumiKatayamaIndex` for graphs without isolated vertices. -/
theorem log_narumiKatayamaIndex (hdeg : ∀ u : V, 0 < G.degree u) :
    Real.log (narumiKatayamaIndex G) = ∑ u : V, Real.log (G.degree u : ℝ) :=
  log_vertexDegreeProd G fun u ↦ Nat.cast_pos.mpr (hdeg u)

/-- Logarithmic evaluation of `mulFirstZagrebVertexIndex` for graphs without isolated vertices. -/
theorem log_mulFirstZagrebVertexIndex (hdeg : ∀ u : V, 0 < G.degree u) :
    Real.log (mulFirstZagrebVertexIndex G) = 2 * ∑ u : V, Real.log (G.degree u : ℝ) := by
  rw [mulFirstZagrebVertexIndex_eq_narumiKatayamaIndex_sq,
    Real.log_pow, log_narumiKatayamaIndex G hdeg]
  ring

/-- Logarithmic evaluation of `mulRandicIndex`. -/
theorem log_mulRandicIndex :
    Real.log (mulRandicIndex G) =
      G.edgeDegreeSum (fun x y ↦ Real.log (1 / Real.sqrt ((x : ℝ) * (y : ℝ))))
        (fun _ _ ↦ by rw [mul_comm]) :=
  G.log_edgeDegreeProd _ fun _ _ h ↦ by
    obtain ⟨hu, hv⟩ := adj_degree_pos G h
    positivity

/-- Logarithmic evaluation of `mulHarmonicIndex`. -/
theorem log_mulHarmonicIndex :
    Real.log (mulHarmonicIndex G) =
      G.edgeDegreeSum (fun x y ↦ Real.log (2 / ((x : ℝ) + (y : ℝ))))
        (fun _ _ ↦ by rw [add_comm]) :=
  G.log_edgeDegreeProd _ fun _ _ h ↦ by
    obtain ⟨hu, hv⟩ := adj_degree_pos G h
    positivity

/-- Logarithmic evaluation of `mulSumConnectivityIndex`. -/
theorem log_mulSumConnectivityIndex :
    Real.log (mulSumConnectivityIndex G) =
      G.edgeDegreeSum (fun x y ↦ Real.log (1 / Real.sqrt ((x : ℝ) + (y : ℝ))))
        (fun _ _ ↦ by rw [add_comm]) :=
  G.log_edgeDegreeProd _ fun _ _ h ↦ by
    obtain ⟨hu, hv⟩ := adj_degree_pos G h
    positivity

/-- Logarithmic evaluation of `mulInverseDegreeIndex`. -/
theorem log_mulInverseDegreeIndex :
    Real.log (mulInverseDegreeIndex G) =
      G.edgeDegreeSum (fun x y ↦ Real.log (1 / (x : ℝ) ^ 2 + 1 / (y : ℝ) ^ 2))
        (fun _ _ ↦ by rw [add_comm]) :=
  G.log_edgeDegreeProd _ fun _ _ h ↦ by
    obtain ⟨hu, hv⟩ := adj_degree_pos G h
    positivity

/-- Logarithmic evaluation of `mulGeometricArithmeticIndex`. -/
theorem log_mulGeometricArithmeticIndex :
    Real.log (mulGeometricArithmeticIndex G) =
      G.edgeDegreeSum (fun x y ↦
          Real.log (2 * Real.sqrt ((x : ℝ) * (y : ℝ)) / ((x : ℝ) + (y : ℝ))))
        (fun x y ↦ by rw [mul_comm (x : ℝ), add_comm (x : ℝ)]) :=
  G.log_edgeDegreeProd _ fun _ _ h ↦ by
    obtain ⟨hu, hv⟩ := adj_degree_pos G h
    positivity

end MultiplicativeIndices

end Papers.arxiv_2306_02511
