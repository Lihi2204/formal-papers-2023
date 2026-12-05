module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cho, Katrin Leschke, Yuta Ogata,
   "Periodic discrete Darboux transforms", arXiv:2307.02649 (arXiv:2307.02649v1),
   https://arxiv.org/abs/2307.02649v1, DOI: https://doi.org/10.1016/j.difgeo.2023.102065.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Independence.DependencyGraph
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2307_02649.ConformalSpheresAndCrossRatio

/-!
# Flat Connections and Darboux Transformations of Discrete Polarised Curves

Discrete gauge theory, projective flat connections, direct-sum decompositions, cross-ratio and
Riccati equations, parallel-section characterizations of discrete Darboux transformations, and
conformal sphere preservation under standard Lean axioms (`arXiv:2307.02649v1`, §§3.1–3.2).

## Main declarations

- `SimpleGraph.intLineGraph` (reused from
  `PaperLib.Probability.Independence.DependencyGraph`), `discDiff`,
  `IsDiscretePolarisedCurve`, `discDualForm`.
- `discCalDMap`, `discCalDEquiv`, `discEta`, `discConnMap`, `discConnEquiv`, `discFlatConn`,
  `discConnMap_eq_lineProj_add`.
- `IsDiscreteDarbouxPair`, `IsDiscFlatConnParallel`,
  `isDiscreteDarbouxPair_of_polarised_iff_isDiscFlatConnParallel`, `IsDiscCalDParallelInt`,
  `isDiscreteDarbouxPair_intLine_iff_exists_discCalDParallel`.
- `discrete_darboux_mem_conformalThreeSphere_iff`, `discrete_darboux_mem_conformalTwoSphere_iff`.

## Source correspondence

Corresponds to `discreteDarboux.tex` (`arXiv:2307.02649v1`),
§§3.1–3.2: `\label{eqn:discretecalD}`, and `\label{cor:discs2}`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2307_02649
open MulOpposite Set
open SimpleGraph (intLineGraph)
open scoped LinearAlgebra.Projectivization Quaternion RightActions

/-! ### 1. Discrete intervals, polarised curves, exterior derivative, and dual $1$-form -/

/-- Adjacency characterization in the integer path graph `SimpleGraph.intLineGraph`. -/
theorem intLineGraph_adj_iff (i j : ℤ) :
    intLineGraph.Adj i j ↔ i + 1 = j ∨ j + 1 = i := by
  rw [SimpleGraph.intLineGraph_adj, abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega
/-- Every integer $n$ is adjacent to $n + 1$ in `intLineGraph`. -/
theorem intLineGraph_adj_succ (n : ℤ) : intLineGraph.Adj n (n + 1) :=
  (intLineGraph_adj_iff n (n + 1)).2 (Or.inl rfl)
/-- Every integer $n$ is adjacent to $n - 1$ in `intLineGraph`. -/
theorem intLineGraph_adj_pred (n : ℤ) : intLineGraph.Adj n (n - 1) :=
  (intLineGraph_adj_iff n (n - 1)).2 (Or.inr (by omega))
/-- `intLineGraph` has no isolated vertices. -/
theorem intLineGraph_no_isolated (n : ℤ) : ∃ m : ℤ, intLineGraph.Adj n m :=
  ⟨n + 1, intLineGraph_adj_succ n⟩
/-- The integer path graph `intLineGraph` is connected. -/
theorem intLineGraph_connected : intLineGraph.Connected := by
  refine intLineGraph.connected_iff_exists_forall_reachable.2 ⟨0, fun n ↦ ?_⟩
  have hnat (k : ℕ) : intLineGraph.Reachable 0 (k : ℤ) := Nat.rec (.refl 0)
    (fun k ih ↦ by simpa using ih.trans (intLineGraph_adj_succ k).reachable) k
  have hneg (k : ℕ) : intLineGraph.Reachable 0 (-(k : ℤ)) := Nat.rec (.refl 0) (fun k ih ↦ by
    rw [show -(((k + 1 : ℕ) : ℤ)) = -(k : ℤ) - 1 by push_cast; ring]
    exact ih.trans (intLineGraph_adj_pred (-(k : ℤ))).reachable) k
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩; exacts [hnat k, hneg k]

/-- Discrete exterior derivative $(\mathrm{d}f)_{ij} = f_i - f_j$ of a $0$-form $f$. -/
def discDiff {ι α : Type*} [Sub α] (f : ι → α) (i j : ι) : α := f i - f j
theorem discDiff_def {ι α : Type*} [Sub α] (f : ι → α) : discDiff f = fun i j ↦ f i - f j := by rfl
@[simp, grind =] theorem discDiff_apply {ι α : Type*} [Sub α] (f : ι → α) (i j : ι) :
    discDiff f i j = f i - f j := by rfl
/-- Diagonal vanishing $(\mathrm{d}f)_{ii} = 0$ of `discDiff`. -/
theorem discDiff_self {ι α : Type*} [AddGroup α] (f : ι → α) (i : ι) : discDiff f i i = 0 :=
  sub_self (f i)
/-- Skew-symmetry $(\mathrm{d}f)_{ji} = -(\mathrm{d}f)_{ij}$ of `discDiff`. -/
theorem discDiff_swap {ι α : Type*} [AddGroup α] (f : ι → α) (i j : ι) :
    discDiff f j i = -discDiff f i j := (neg_sub (f i) (f j)).symm

section PolarisedAndDual
variable {ι : Type*} {G : SimpleGraph ι} {m : ι → ι → ℝ} {lam : ℝ} {x : ι → ℍ[ℝ]} {i j : ι}

/-- Polarised discrete curve: symmetric nonzero edge weights and distinct adjacent vertices. -/
def IsDiscretePolarisedCurve (G : SimpleGraph ι) (m : ι → ι → ℝ) (x : ι → ℍ[ℝ]) : Prop :=
  (∀ i j, G.Adj i j → m i j = m j i) ∧ (∀ i j, G.Adj i j → m i j ≠ 0) ∧
    (∀ i j, G.Adj i j → x i ≠ x j)
theorem isDiscretePolarisedCurve_def (G : SimpleGraph ι) (m : ι → ι → ℝ) (x : ι → ℍ[ℝ]) :
    IsDiscretePolarisedCurve G m x = ((∀ i j, G.Adj i j → m i j = m j i) ∧
      (∀ i j, G.Adj i j → m i j ≠ 0) ∧ (∀ i j, G.Adj i j → x i ≠ x j)) := by rfl
@[simp, grind =] theorem isDiscretePolarisedCurve_iff : IsDiscretePolarisedCurve G m x ↔
    (∀ i j, G.Adj i j → m i j = m j i) ∧ (∀ i j, G.Adj i j → m i j ≠ 0) ∧
      (∀ i j, G.Adj i j → x i ≠ x j) := by rfl
/-- Symmetry of $m$ on adjacent vertices of a discrete polarised curve. -/
theorem IsDiscretePolarisedCurve.symm_weight (hx : IsDiscretePolarisedCurve G m x)
    (hadj : G.Adj i j) : m i j = m j i := (isDiscretePolarisedCurve_iff.1 hx).1 i j hadj
/-- Non-vanishing of $m$ on adjacent vertices of a discrete polarised curve. -/
theorem IsDiscretePolarisedCurve.weight_ne_zero (hx : IsDiscretePolarisedCurve G m x)
    (hadj : G.Adj i j) : m i j ≠ 0 := (isDiscretePolarisedCurve_iff.1 hx).2.1 i j hadj
/-- Distinctness of adjacent vertex values of a discrete polarised curve. -/
theorem IsDiscretePolarisedCurve.ne_of_adj (hx : IsDiscretePolarisedCurve G m x)
    (hadj : G.Adj i j) : x i ≠ x j := (isDiscretePolarisedCurve_iff.1 hx).2.2 i j hadj

/-- Discrete dual $1$-form $(\mathrm{d}x^d)_{ij} = m_{ij}^{-1} (\mathrm{d}x_{ij})^{-1}$. -/
def discDualForm (m : ι → ι → ℝ) (x : ι → ℍ[ℝ]) (i j : ι) : ℍ[ℝ] := (m i j)⁻¹ • (discDiff x i j)⁻¹
theorem discDualForm_def (m : ι → ι → ℝ) (x : ι → ℍ[ℝ]) (i j : ι) :
    discDualForm m x i j = (m i j)⁻¹ • (discDiff x i j)⁻¹ := by rfl
/-- Right pairing $(\mathrm{d}x)_{ij} (\mathrm{d}x^d)_{ij} = m_{ij}^{-1}$ when $x_i \neq x_j$. -/
theorem discDiff_mul_discDualForm (m : ι → ι → ℝ) (hx_ne : x i ≠ x j) :
    discDiff x i j * discDualForm m x i j = (((m i j)⁻¹ : ℝ) : ℍ[ℝ]) := by
  rw [discDualForm_def, discDiff_apply, Algebra.mul_smul_comm,
    mul_inv_cancel₀ (sub_ne_zero.2 hx_ne), ← Quaternion.coe_mul_eq_smul, mul_one]
/-- Left pairing $(\mathrm{d}x^d)_{ij} (\mathrm{d}x)_{ij} = m_{ij}^{-1}$ when $x_i \neq x_j$. -/
theorem discDualForm_mul_discDiff (m : ι → ι → ℝ) (hx_ne : x i ≠ x j) :
    discDualForm m x i j * discDiff x i j = (((m i j)⁻¹ : ℝ) : ℍ[ℝ]) := by
  rw [discDualForm_def, discDiff_apply, Algebra.smul_mul_assoc,
    inv_mul_cancel₀ (sub_ne_zero.2 hx_ne), ← Quaternion.coe_mul_eq_smul, mul_one]
/-- Skew-symmetry $(\mathrm{d}x^d)_{ji} = -(\mathrm{d}x^d)_{ij}$ under $m_{ij} = m_{ji}$. -/
theorem discDualForm_swap (x : ι → ℍ[ℝ]) (hm_symm : m i j = m j i) :
    discDualForm m x j i = -discDualForm m x i j := by
  rw [discDualForm_def, discDualForm_def, ← hm_symm, discDiff_swap, inv_neg, smul_neg]

/-! ### 2. Linear family $\mathcal{D}^\lambda_{ji}$, gauge family, and flat connection -/

/-- The right-$\mathbb{H}$-linear family $\mathcal{D}^\lambda_{ji}$ on $\mathbb{H}^2$. -/
def discCalDMap (m : ι → ι → ℝ) (lam : ℝ) (x : ι → ℍ[ℝ]) (j i : ι) :
    (Fin 2 → ℍ[ℝ]) →ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin 2 → ℍ[ℝ]) :=
  LinearMap.id + quatMatMap 0 (discDiff x i j) (lam • discDualForm m x i j) 0
theorem discCalDMap_def (m : ι → ι → ℝ) (lam : ℝ) (x : ι → ℍ[ℝ]) (j i : ι) :
    discCalDMap m lam x j i =
      LinearMap.id + quatMatMap 0 (discDiff x i j) (lam • discDualForm m x i j) 0 := by rfl
@[simp, grind =] theorem discCalDMap_apply_zero (m : ι → ι → ℝ) (lam : ℝ) (x : ι → ℍ[ℝ])
    (j i : ι) (v : Fin 2 → ℍ[ℝ]) :
    discCalDMap m lam x j i v 0 = v 0 + discDiff x i j * v 1 := by simp [discCalDMap]
@[simp, grind =] theorem discCalDMap_apply_one (m : ι → ι → ℝ) (lam : ℝ) (x : ι → ℍ[ℝ])
    (j i : ι) (v : Fin 2 → ℍ[ℝ]) :
    discCalDMap m lam x j i v 1 = v 1 + lam • (discDualForm m x i j * v 0) := by
  simp [discCalDMap, Algebra.smul_mul_assoc]

private lemma one_sub_div_ne_zero {lam m_ij : ℝ} (hm_ne : m_ij ≠ 0) (hlam : lam ≠ m_ij) :
    1 - lam / m_ij ≠ 0 := fun h ↦ hlam <| by
  have h1 : lam / m_ij = 1 := (sub_eq_zero.1 h).symm; rwa [div_eq_iff hm_ne, one_mul] at h1
private lemma real_smul_eq_op_smul (r : ℝ) (v : Fin 2 → ℍ[ℝ]) : r • v = v <• (r : ℍ[ℝ]) :=
  funext fun k ↦ (Quaternion.mul_coe_eq_smul r (v k)).symm

/-- Composing $\mathcal{D}^\lambda_{ij}$ and $\mathcal{D}^\lambda_{ji}$ scales $\mathrm{id}$ by
$1 - \lambda / m_{ij}$. -/
theorem discCalDMap_comp_swap (lam : ℝ) (hm_symm : m i j = m j i) (hx_ne : x i ≠ x j) :
    (discCalDMap m lam x i j).comp (discCalDMap m lam x j i) =
      (1 - lam / m i j) • LinearMap.id := by
  refine LinearMap.ext fun v ↦ funext <| Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp only [LinearMap.comp_apply, discCalDMap_apply_zero, discCalDMap_apply_one,
      LinearMap.smul_apply, LinearMap.id_coe, id_eq, Pi.smul_apply]
    rw [mul_add, Algebra.mul_smul_comm, discDiff_swap x i j, neg_mul, neg_mul,
      ← mul_assoc (discDiff x i j), smul_neg, discDiff_mul_discDualForm m hx_ne,
      Quaternion.coe_mul_eq_smul, smul_smul, ← div_eq_mul_inv, sub_smul, one_smul]; abel
  · simp only [LinearMap.comp_apply, discCalDMap_apply_zero, discCalDMap_apply_one,
      LinearMap.smul_apply, LinearMap.id_coe, id_eq, Pi.smul_apply]
    rw [mul_add, smul_add, discDualForm_swap x hm_symm, neg_mul, neg_mul, smul_neg, smul_neg,
      ← mul_assoc, discDualForm_mul_discDiff m hx_ne, Quaternion.coe_mul_eq_smul, smul_smul,
      ← div_eq_mul_inv, sub_smul, one_smul]; abel

/-- Automorphism $\mathcal{D}^\lambda_{ji}$ of $\mathbb{H}^2$ for $\lambda \neq m_{ij}$. -/
def discCalDEquiv (hm_symm : m i j = m j i) (hm_ne : m i j ≠ 0) (hx_ne : x i ≠ x j)
    (hlam : lam ≠ m i j) : (Fin 2 → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin 2 → ℍ[ℝ]) :=
  LinearEquiv.ofLinearMap (discCalDMap m lam x j i) ((1 - lam / m i j)⁻¹ • discCalDMap m lam x i j)
    (by rw [LinearMap.comp_smul, discCalDMap_comp_swap lam hm_symm.symm hx_ne.symm, ← hm_symm,
          smul_smul, inv_mul_cancel₀ (one_sub_div_ne_zero hm_ne hlam), one_smul])
    (by rw [LinearMap.smul_comp, discCalDMap_comp_swap lam hm_symm hx_ne,
          smul_smul, inv_mul_cancel₀ (one_sub_div_ne_zero hm_ne hlam), one_smul])
@[simp, grind =] theorem discCalDEquiv_apply (hm_symm : m i j = m j i) (hm_ne : m i j ≠ 0)
    (hx_ne : x i ≠ x j) (hlam : lam ≠ m i j) (v : Fin 2 → ℍ[ℝ]) :
    discCalDEquiv hm_symm hm_ne hx_ne hlam v = discCalDMap m lam x j i v := by rfl
@[simp] theorem discCalDEquiv_toLinearMap (hm_symm : m i j = m j i) (hm_ne : m i j ≠ 0)
    (hx_ne : x i ≠ x j) (hlam : lam ≠ m i j) :
    (discCalDEquiv hm_symm hm_ne hx_ne hlam).toLinearMap = discCalDMap m lam x j i := by rfl
@[simp, grind =] theorem discCalDEquiv_symm_apply (hm_symm : m i j = m j i) (hm_ne : m i j ≠ 0)
    (hx_ne : x i ≠ x j) (hlam : lam ≠ m i j) (v : Fin 2 → ℍ[ℝ]) :
    (discCalDEquiv hm_symm hm_ne hx_ne hlam).symm v =
      (1 - lam / m i j)⁻¹ • discCalDMap m lam x i j v := by rfl

/-- The rank-$1$ discrete connection $1$-form endomorphism $\eta_{ji}$ on $\mathbb{H}^2$. -/
def discEta (m : ι → ι → ℝ) (x : ι → ℍ[ℝ]) (j i : ι) :
    (Fin 2 → ℍ[ℝ]) →ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin 2 → ℍ[ℝ]) :=
  quatMatMap (x j * discDualForm m x i j) (-(x j * discDualForm m x i j * x i))
    (discDualForm m x i j) (-(discDualForm m x i j * x i))
theorem discEta_def (m : ι → ι → ℝ) (x : ι → ℍ[ℝ]) (j i : ι) : discEta m x j i =
  quatMatMap (x j * discDualForm m x i j) (-(x j * discDualForm m x i j * x i))
    (discDualForm m x i j) (-(discDualForm m x i j * x i)) := by rfl
/-- Rank-$1$ evaluation formula $\eta_{ji} v = \psi(x_j)\,(\mathrm{d}x^d)_{ij}(v_0 - x_i v_1)$. -/
theorem discEta_apply_eq_affineLift (m : ι → ι → ℝ) (x : ι → ℍ[ℝ]) (j i : ι) (v : Fin 2 → ℍ[ℝ]) :
    discEta m x j i v = affineLift (x j) <• (discDualForm m x i j * (v 0 - x i * v 1)) := by
  refine funext <| Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp only [discEta_def, quatMatMap_apply_zero, affineLift_op_smul, Matrix.cons_val_zero]
    rw [mul_sub, mul_sub, neg_mul, sub_eq_add_neg]; simp only [mul_assoc]
  · simp only [discEta_def, quatMatMap_apply_one, affineLift_op_smul, Matrix.cons_val_one,
      Matrix.cons_val_zero]; rw [mul_sub, neg_mul, sub_eq_add_neg]; simp only [mul_assoc]
@[simp, grind =] theorem discEta_affineLift_source (m : ι → ι → ℝ) (x : ι → ℍ[ℝ]) (j i : ι) :
    discEta m x j i (affineLift (x i)) = 0 := by rw [discEta_apply_eq_affineLift]; simp
/-- Action of $\eta_{ji}$ on $\psi(x_j)$: $\eta_{ji} \psi(x_j) = -m_{ij}^{-1} \psi(x_j)$. -/
theorem discEta_affineLift_target (m : ι → ι → ℝ) (hx_ne : x i ≠ x j) :
    discEta m x j i (affineLift (x j)) = -((m i j)⁻¹ • affineLift (x j)) := by
  rw [discEta_apply_eq_affineLift, affineLift_zero, affineLift_one, mul_one,
    show x j - x i = -discDiff x i j from (neg_sub _ _).symm, mul_neg,
    discDualForm_mul_discDiff m hx_ne, real_smul_eq_op_smul]
  exact funext <| Fin.forall_fin_two.2 ⟨by simp, by simp⟩
/-- On a polarised edge, the image of $\eta_{ji}$ is $\psi(x_j)\mathbb{H}$. -/
theorem range_discEta (hm_ne : m i j ≠ 0) (hx_ne : x i ≠ x j) :
    LinearMap.range (discEta m x j i) = (affineChartPt (x j)).submodule := by
  rw [submodule_affineChartPt]; refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩; rw [discEta_apply_eq_affineLift]
    exact Submodule.smul_mem _ (op _) (Submodule.subset_span rfl)
  · rw [Submodule.span_singleton_le_iff_mem]; refine ⟨-(m i j • affineLift (x j)), ?_⟩
    rw [map_neg, real_smul_eq_op_smul, (discEta m x j i).map_smul (op (m i j : ℍ[ℝ])),
      ← real_smul_eq_op_smul, discEta_affineLift_target m hx_ne, smul_neg, neg_neg, smul_smul,
      mul_inv_cancel₀ hm_ne, one_smul]
/-- On a polarised edge, the kernel of $\eta_{ji}$ is $\psi(x_i)\mathbb{H}$. -/
theorem ker_discEta (hm_ne : m i j ≠ 0) (hx_ne : x i ≠ x j) :
    LinearMap.ker (discEta m x j i) = (affineChartPt (x i)).submodule := by
  have hd_ne : discDualForm m x i j ≠ 0 := smul_ne_zero_iff.2
    ⟨inv_ne_zero hm_ne, inv_ne_zero (sub_ne_zero.2 hx_ne)⟩
  rw [submodule_affineChartPt]; refine le_antisymm (fun v hv ↦ ?_) ?_
  · rw [LinearMap.mem_ker, discEta_apply_eq_affineLift] at hv
    have hv1 : discDualForm m x i j * (v 0 - x i * v 1) = 0 := by
      simpa [affineLift_op_smul] using congrFun hv 1
    have hsub : v 0 = x i * v 1 := sub_eq_zero.1 ((mul_eq_zero.1 hv1).resolve_left hd_ne)
    rw [show v = affineLift (x i) <• v 1 from
      funext <| Fin.forall_fin_two.2 ⟨by simp [hsub], by simp⟩]
    exact Submodule.smul_mem _ (op (v 1)) (Submodule.subset_span rfl)
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    exact discEta_affineLift_source m x j i

/-- Gauge-transformed family $\mathrm{d}^\lambda_{ji} = \mathrm{id} + \lambda \eta_{ji}$. -/
def discConnMap (m : ι → ι → ℝ) (lam : ℝ) (x : ι → ℍ[ℝ]) (j i : ι) :
    (Fin 2 → ℍ[ℝ]) →ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin 2 → ℍ[ℝ]) := LinearMap.id + lam • discEta m x j i
theorem discConnMap_def (m : ι → ι → ℝ) (lam : ℝ) (x : ι → ℍ[ℝ]) (j i : ι) :
    discConnMap m lam x j i = LinearMap.id + lam • discEta m x j i := by rfl
@[simp, grind =] theorem discConnMap_apply (m : ι → ι → ℝ) (lam : ℝ) (x : ι → ℍ[ℝ]) (j i : ι)
    (v : Fin 2 → ℍ[ℝ]) : discConnMap m lam x j i v = v + lam • discEta m x j i v := by rfl
/-- $(\mathrm{d}^\lambda_{ji})$ fixes `affineLift (x i)`. -/
theorem discConnMap_affineLift_source (m : ι → ι → ℝ) (lam : ℝ) (x : ι → ℍ[ℝ]) (j i : ι) :
    discConnMap m lam x j i (affineLift (x i)) = affineLift (x i) := by simp
/-- Action $\mathrm{d}^\lambda_{ji} \psi(x_j) = \frac{m_{ij} - \lambda}{m_{ij}} \psi(x_j)$. -/
theorem discConnMap_affineLift_target (lam : ℝ) (hm_ne : m i j ≠ 0) (hx_ne : x i ≠ x j) :
    discConnMap m lam x j i (affineLift (x j)) = ((m i j - lam) / m i j) • affineLift (x j) := by
  rw [show (m i j - lam) / m i j = 1 - lam * (m i j)⁻¹ by rw [sub_div, div_self hm_ne,
    div_eq_mul_inv], sub_smul, one_smul, discConnMap_apply, discEta_affineLift_target m hx_ne,
    smul_neg, smul_smul, sub_eq_add_neg]
/-- Gauge identity $\mathcal{G}(x_j) \circ \mathcal{D}^\lambda_{ji} \circ \mathcal{G}(x_i)^{-1} =
\mathrm{d}^\lambda_{ji}$. -/
theorem curveGauge_comp_discCalDMap_comp_symm (m : ι → ι → ℝ) (lam : ℝ) (x : ι → ℍ[ℝ]) (j i : ι) :
    (curveGauge (x j)).toLinearMap.comp
        ((discCalDMap m lam x j i).comp (curveGauge (x i)).symm.toLinearMap) =
      discConnMap m lam x j i := by
  refine LinearMap.ext fun v ↦ funext <| Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, curveGauge_symm_apply_zero,
      curveGauge_symm_apply_one, discCalDMap_apply_zero, discCalDMap_apply_one,
      curveGauge_apply_zero, discDiff_apply, discConnMap_apply, Pi.add_apply, Pi.smul_apply,
      discEta_apply_eq_affineLift, affineLift_op_smul, Matrix.cons_val_zero]
    rw [mul_add, Algebra.mul_smul_comm, sub_mul]; abel
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, curveGauge_symm_apply_zero,
      curveGauge_symm_apply_one, discCalDMap_apply_one, curveGauge_apply_one, discConnMap_apply,
      Pi.add_apply, Pi.smul_apply, discEta_apply_eq_affineLift, affineLift_op_smul,
      Matrix.cons_val_one, Matrix.cons_val_zero]
/-- Composing $\mathrm{d}^\lambda_{ij}$ and $\mathrm{d}^\lambda_{ji}$ scales $\mathrm{id}$ by
$1 - \lambda / m_{ij}$. -/
theorem discConnMap_comp_swap (lam : ℝ) (hm_symm : m i j = m j i) (hx_ne : x i ≠ x j) :
    (discConnMap m lam x i j).comp (discConnMap m lam x j i) =
      (1 - lam / m i j) • LinearMap.id := by
  rw [← curveGauge_comp_discCalDMap_comp_symm m lam x i j,
    ← curveGauge_comp_discCalDMap_comp_symm m lam x j i]; refine LinearMap.ext fun v ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  have hcomp := LinearMap.congr_fun (discCalDMap_comp_swap lam hm_symm hx_ne)
    ((curveGauge (x i)).symm v)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq] at hcomp
  rw [hcomp, real_smul_eq_op_smul, (curveGauge (x i)).map_smul,
    LinearEquiv.apply_symm_apply, ← real_smul_eq_op_smul]; rfl

/-- Automorphism $\mathrm{d}^\lambda_{ji}$ of $\mathbb{H}^2$ for $\lambda \neq m_{ij}$. -/
def discConnEquiv (hm_symm : m i j = m j i) (hm_ne : m i j ≠ 0) (hx_ne : x i ≠ x j)
    (hlam : lam ≠ m i j) : (Fin 2 → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin 2 → ℍ[ℝ]) :=
  LinearEquiv.ofLinearMap (discConnMap m lam x j i) ((1 - lam / m i j)⁻¹ • discConnMap m lam x i j)
    (by rw [LinearMap.comp_smul, discConnMap_comp_swap lam hm_symm.symm hx_ne.symm, ← hm_symm,
          smul_smul, inv_mul_cancel₀ (one_sub_div_ne_zero hm_ne hlam), one_smul])
    (by rw [LinearMap.smul_comp, discConnMap_comp_swap lam hm_symm hx_ne,
          smul_smul, inv_mul_cancel₀ (one_sub_div_ne_zero hm_ne hlam), one_smul])
@[simp, grind =] theorem discConnEquiv_apply (hm_symm : m i j = m j i) (hm_ne : m i j ≠ 0)
    (hx_ne : x i ≠ x j) (hlam : lam ≠ m i j) (v : Fin 2 → ℍ[ℝ]) :
    discConnEquiv hm_symm hm_ne hx_ne hlam v = discConnMap m lam x j i v := by rfl
@[simp] theorem discConnEquiv_toLinearMap (hm_symm : m i j = m j i) (hm_ne : m i j ≠ 0)
    (hx_ne : x i ≠ x j) (hlam : lam ≠ m i j) :
    (discConnEquiv hm_symm hm_ne hx_ne hlam).toLinearMap = discConnMap m lam x j i := by rfl
/-- Gauge conjugation relation between `discConnEquiv` and `discCalDEquiv`. -/
theorem discConnEquiv_eq_curveGauge_trans (hm_symm : m i j = m j i) (hm_ne : m i j ≠ 0)
    (hx_ne : x i ≠ x j) (hlam : lam ≠ m i j) :
    discConnEquiv hm_symm hm_ne hx_ne hlam = (curveGauge (x i)).symm.trans
      ((discCalDEquiv hm_symm hm_ne hx_ne hlam).trans (curveGauge (x j))) :=
  LinearEquiv.ext fun v ↦
    (LinearMap.congr_fun (curveGauge_comp_discCalDMap_comp_symm m lam x j i) v).symm

/-- Discrete flat connection $(\mathrm{d}^\lambda)^P_{ji} : \mathbb{HP}^1 \simeq \mathbb{HP}^1$. -/
def discFlatConn (hm_symm : m i j = m j i) (hm_ne : m i j ≠ 0) (hx_ne : x i ≠ x j)
    (hlam : lam ≠ m i j) : QuatProjLine ≃ QuatProjLine :=
  MulAction.toPerm (discConnEquiv hm_symm hm_ne hx_ne hlam)
theorem discFlatConn_def (hm_symm : m i j = m j i) (hm_ne : m i j ≠ 0) (hx_ne : x i ≠ x j)
    (hlam : lam ≠ m i j) : discFlatConn hm_symm hm_ne hx_ne hlam =
      MulAction.toPerm (discConnEquiv hm_symm hm_ne hx_ne hlam) := by rfl
@[simp, grind =] theorem discFlatConn_apply (hm_symm : m i j = m j i) (hm_ne : m i j ≠ 0)
    (hx_ne : x i ≠ x j) (hlam : lam ≠ m i j) (p : QuatProjLine) :
    discFlatConn hm_symm hm_ne hx_ne hlam p = discConnEquiv hm_symm hm_ne hx_ne hlam • p := by rfl
/-- Discrete connection symmetry $(\mathrm{d}^\lambda)^P_{ij} \circ (\mathrm{d}^\lambda)^P_{ji} =
\mathrm{id}_{\mathbb{HP}^1}$. -/
theorem discFlatConn_trans_swap (hm_symm : m i j = m j i) (hm_ne : m i j ≠ 0) (hx_ne : x i ≠ x j)
    (hlam : lam ≠ m i j) :
    (discFlatConn hm_symm hm_ne hx_ne hlam).trans
        (discFlatConn hm_symm.symm (hm_symm ▸ hm_ne) hx_ne.symm (hm_symm ▸ hlam)) =
      Equiv.refl QuatProjLine := by
  ext p; induction p using Projectivization.ind with | h v hv =>
    simp only [Equiv.trans_apply, Equiv.refl_apply, discFlatConn_apply, Projectivization.smul_mk]
    rw [Projectivization.mk_eq_mk_iff']; refine ⟨op ((1 - lam / m i j : ℝ) : ℍ[ℝ]), ?_⟩
    have hcomp := LinearMap.congr_fun (discConnMap_comp_swap lam hm_symm hx_ne) v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq] at hcomp
    simpa only [LinearEquiv.smul_def, discConnEquiv_apply, real_smul_eq_op_smul] using hcomp.symm
@[simp] theorem discFlatConn_symm (hm_symm : m i j = m j i) (hm_ne : m i j ≠ 0)
    (hx_ne : x i ≠ x j) (hlam : lam ≠ m i j) :
    (discFlatConn hm_symm hm_ne hx_ne hlam).symm =
      discFlatConn hm_symm.symm (hm_symm ▸ hm_ne) hx_ne.symm (hm_symm ▸ hlam) := by
  ext p; rw [Equiv.symm_apply_eq]
  have h := Equiv.congr_fun (discFlatConn_trans_swap hm_symm.symm (hm_symm ▸ hm_ne)
    hx_ne.symm (hm_symm ▸ hlam)) p
  rw [Equiv.trans_apply, Equiv.refl_apply] at h; exact h.symm
/-- $(\mathrm{d}^\lambda)^P_{ji}$ fixes `affineChartPt (x i)`. -/
theorem discFlatConn_affineChartPt_source (hm_symm : m i j = m j i) (hm_ne : m i j ≠ 0)
    (hx_ne : x i ≠ x j) (hlam : lam ≠ m i j) :
    discFlatConn hm_symm hm_ne hx_ne hlam (affineChartPt (x i)) = affineChartPt (x i) := by
  rw [discFlatConn_apply, affineChartPt_def, Projectivization.smul_mk,
    Projectivization.mk_eq_mk_iff']; exact ⟨1, by simp [LinearEquiv.smul_def]⟩

/-! ### 3. Direct-sum decomposition of $\mathrm{d}^\lambda_{ji}$ -/

/-- Direct-sum decomposition $\mathrm{d}^\lambda_{ji} = \pi_i + \frac{m_{ij} - \lambda}{m_{ij}}
\pi_j$ relative to $\mathbb{H}^2 = L_i \oplus L_j$. -/
theorem discConnMap_eq_lineProj_add (lam : ℝ) (hm_ne : m i j ≠ 0) (hx_ne : x i ≠ x j) :
    discConnMap m lam x j i =
      lineProj (x i) (x j) + ((m i j - lam) / m i j) • lineProj (x j) (x i) := by
  refine LinearMap.ext fun v ↦ ?_
  have hv := LinearMap.congr_fun (lineProj_add_lineProj hx_ne) v
  simp only [LinearMap.add_apply, LinearMap.id_coe, id_eq, lineProj_apply] at hv
  let rhs := lineProj (x i) (x j) + ((m i j - lam) / m i j) • lineProj (x j) (x i)
  change discConnMap m lam x j i v = rhs v
  rw [← hv, map_add, map_add, (discConnMap m lam x j i).map_smul, rhs.map_smul,
    (discConnMap m lam x j i).map_smul, rhs.map_smul,
    show discConnMap m lam x j i (affineLift (x i)) = rhs (affineLift (x i)) by
      simp [rhs, lineProj_affineLift_self hx_ne],
    show discConnMap m lam x j i (affineLift (x j)) = rhs (affineLift (x j)) by
      rw [discConnMap_affineLift_target lam hm_ne hx_ne]
      simp [rhs, lineProj_affineLift_self hx_ne.symm]]
end PolarisedAndDual

/-! ### 4. Discrete Darboux pairs, Riccati equations, and parallel sections -/

section DarbouxPairs
variable {ι : Type*} {G : SimpleGraph ι} {m : ι → ι → ℝ} {μ : ℝ} {x xHat : ι → ℍ[ℝ]} {i j : ι}

/-- Discrete Darboux pair $(x, \hat{x})$ with parameter $\mu$: $x$ polarised, $\hat{x}_i \neq x_i$,
$\mu \neq m_{ij}$, and $\mathrm{cr}(x_i, x_j, \hat{x}_j, \hat{x}_i) = \mu / m_{ij}$ on edges. -/
def IsDiscreteDarbouxPair (G : SimpleGraph ι) (m : ι → ι → ℝ) (μ : ℝ) (x xHat : ι → ℍ[ℝ]) : Prop :=
  IsDiscretePolarisedCurve G m x ∧ (∀ i, xHat i ≠ x i) ∧ (∀ i j, G.Adj i j → μ ≠ m i j) ∧
    (∀ i j, G.Adj i j → quatCrossRatio (x i) (x j) (xHat j) (xHat i) = ((μ / m i j : ℝ) : ℍ[ℝ]))
theorem isDiscreteDarbouxPair_def (G : SimpleGraph ι) (m : ι → ι → ℝ) (μ : ℝ) (x xHat : ι → ℍ[ℝ]) :
    IsDiscreteDarbouxPair G m μ x xHat = (IsDiscretePolarisedCurve G m x ∧ (∀ i, xHat i ≠ x i) ∧
      (∀ i j, G.Adj i j → μ ≠ m i j) ∧ (∀ i j, G.Adj i j →
        quatCrossRatio (x i) (x j) (xHat j) (xHat i) = ((μ / m i j : ℝ) : ℍ[ℝ]))) := by rfl
@[simp, grind =] theorem isDiscreteDarbouxPair_iff : IsDiscreteDarbouxPair G m μ x xHat ↔
    IsDiscretePolarisedCurve G m x ∧ (∀ i, xHat i ≠ x i) ∧ (∀ i j, G.Adj i j → μ ≠ m i j) ∧
      (∀ i j, G.Adj i j →
        quatCrossRatio (x i) (x j) (xHat j) (xHat i) = ((μ / m i j : ℝ) : ℍ[ℝ])) := by rfl
/-- Underlying discrete polarised curve of a discrete Darboux pair. -/
theorem IsDiscreteDarbouxPair.isDiscretePolarisedCurve_left
    (h : IsDiscreteDarbouxPair G m μ x xHat) : IsDiscretePolarisedCurve G m x :=
  (isDiscreteDarbouxPair_iff.1 h).1
/-- Pointwise distinctness $\hat{x}_i \neq x_i$ of a discrete Darboux pair. -/
theorem IsDiscreteDarbouxPair.ne_self (h : IsDiscreteDarbouxPair G m μ x xHat) (i : ι) :
    xHat i ≠ x i := (isDiscreteDarbouxPair_iff.1 h).2.1 i
/-- Edgewise non-degeneracy $\mu \neq m_{ij}$ of a discrete Darboux pair. -/
theorem IsDiscreteDarbouxPair.param_ne_weight (h : IsDiscreteDarbouxPair G m μ x xHat)
    (hadj : G.Adj i j) : μ ≠ m i j := (isDiscreteDarbouxPair_iff.1 h).2.2.1 i j hadj
/-- Cross-ratio equation on an edge of a discrete Darboux pair. -/
theorem IsDiscreteDarbouxPair.quatCrossRatio_eq (h : IsDiscreteDarbouxPair G m μ x xHat)
    (hadj : G.Adj i j) :
    quatCrossRatio (x i) (x j) (xHat j) (xHat i) = ((μ / m i j : ℝ) : ℍ[ℝ]) :=
  (isDiscreteDarbouxPair_iff.1 h).2.2.2 i j hadj
/-- Concircularity of $x_i, x_j, \hat{x}_j, \hat{x}_i$ on every edge of a Darboux pair. -/
theorem exists_conformalCircle_of_isDiscreteDarbouxPair (h : IsDiscreteDarbouxPair G m μ x xHat)
    (hadj : G.Adj i j) : ∃ C : Set QuatProjLine, IsConformalCircle C ∧ affineChartPt (x i) ∈ C ∧
      affineChartPt (x j) ∈ C ∧ affineChartPt (xHat j) ∈ C ∧ affineChartPt (xHat i) ∈ C :=
  exists_conformalCircle_of_quatCrossRatio_real (h.quatCrossRatio_eq hadj)
/-- Edgewise equivalence between the cross-ratio condition and the discrete Riccati equation. -/
theorem quatCrossRatio_eq_div_iff_riccati (m : ι → ι → ℝ) (μ : ℝ)
    (hx_ne : x i ≠ x j) (hj : xHat j ≠ x j) (hi : xHat i ≠ x i) :
    quatCrossRatio (x i) (x j) (xHat j) (xHat i) = ((μ / m i j : ℝ) : ℍ[ℝ]) ↔
      discDiff xHat i j = μ • ((xHat j - x j) * discDualForm m x i j * (xHat i - x i)) := by
  rw [quatCrossRatio_eq_real_iff hx_ne hj hi (μ / m i j), discDiff_apply, discDualForm_def,
    discDiff_apply, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, div_eq_mul_inv]
/-- Equivalence between `IsDiscreteDarbouxPair` and the discrete Riccati equation for $\hat{x}$. -/
theorem isDiscreteDarbouxPair_iff_riccati : IsDiscreteDarbouxPair G m μ x xHat ↔
    IsDiscretePolarisedCurve G m x ∧ (∀ i, xHat i ≠ x i) ∧ (∀ i j, G.Adj i j → μ ≠ m i j) ∧
      (∀ i j, G.Adj i j →
        discDiff xHat i j = μ • ((xHat j - x j) * discDualForm m x i j * (xHat i - x i))) := by
  rw [isDiscreteDarbouxPair_iff]
  exact and_congr_right fun hx ↦ and_congr_right fun hdist ↦ and_congr_right fun _ ↦
    forall₂_congr fun i j ↦ imp_congr_right fun hadj ↦
      quatCrossRatio_eq_div_iff_riccati m μ (hx.ne_of_adj hadj) (hdist j) (hdist i)
/-- Discrete Riccati equation for $\mathrm{d}\hat{x}_{ij}$ on an edge of a Darboux pair. -/
theorem IsDiscreteDarbouxPair.discDiff_eq (h : IsDiscreteDarbouxPair G m μ x xHat)
    (hadj : G.Adj i j) :
    discDiff xHat i j = μ • ((xHat j - x j) * discDualForm m x i j * (xHat i - x i)) :=
  (isDiscreteDarbouxPair_iff_riccati.1 h).2.2.2 i j hadj
/-- Equivalence between `IsDiscreteDarbouxPair` and Riccati for $T = \hat{x} - x$. -/
theorem isDiscreteDarbouxPair_iff_riccati_sub : IsDiscreteDarbouxPair G m μ x xHat ↔
    IsDiscretePolarisedCurve G m x ∧ (∀ i, xHat i ≠ x i) ∧ (∀ i j, G.Adj i j → μ ≠ m i j) ∧
      (∀ i j, G.Adj i j → discDiff (fun k ↦ xHat k - x k) i j =
        -discDiff x i j + μ • ((xHat j - x j) * discDualForm m x i j * (xHat i - x i))) := by
  rw [isDiscreteDarbouxPair_iff_riccati]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun i j ↦ imp_congr_right fun _ ↦ ?_
  simp only [discDiff_apply]
  rw [show xHat i - x i - (xHat j - x j) = -(x i - x j) + (xHat i - xHat j) by abel,
    add_left_cancel_iff]
/-- Discrete Riccati equation for $T = \hat{x} - x$ on an edge of a discrete Darboux pair. -/
theorem IsDiscreteDarbouxPair.discDiff_sub_eq (h : IsDiscreteDarbouxPair G m μ x xHat)
    (hadj : G.Adj i j) : discDiff (fun k ↦ xHat k - x k) i j =
      -discDiff x i j + μ • ((xHat j - x j) * discDualForm m x i j * (xHat i - x i)) :=
  (isDiscreteDarbouxPair_iff_riccati_sub.1 h).2.2.2 i j hadj

/-- Non-coincidence across edges: $\mu \neq m_{ij}$ forces $\hat{x}_i \neq x_j$. -/
theorem xHat_ne_x_adj_of_isDiscreteDarbouxPair (h : IsDiscreteDarbouxPair G m μ x xHat)
    (hadj : G.Adj i j) : xHat i ≠ x j := by
  intro heq; have hric := h.discDiff_eq hadj
  rw [discDiff_apply, heq, show x j - x i = -discDiff x i j from (neg_sub _ _).symm, mul_neg,
    mul_assoc (xHat j - x j), discDualForm_mul_discDiff m
      (h.isDiscretePolarisedCurve_left.ne_of_adj hadj),
    Quaternion.mul_coe_eq_smul, smul_neg, smul_smul, ← div_eq_mul_inv] at hric
  have hzero : (1 - μ / m i j) • (xHat j - x j) = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]
    exact (neg_sub _ _).symm.trans ((congrArg Neg.neg hric).trans (neg_neg _))
  exact one_sub_div_ne_zero (h.isDiscretePolarisedCurve_left.weight_ne_zero hadj)
    (h.param_ne_weight hadj) ((smul_eq_zero.1 hzero).resolve_right (sub_ne_zero.2 (h.ne_self j)))

private lemma mul_comm_of_mul_eq_coe {u v : ℍ[ℝ]} {r : ℝ} (hu : u ≠ 0)
    (h : u * v = (r : ℍ[ℝ])) : v * u = (r : ℍ[ℝ]) := by
  calc v * u = u⁻¹ * (u * v) * u := by rw [← mul_assoc, inv_mul_cancel₀ hu, one_mul]
    _ = (r : ℍ[ℝ]) := by rw [h, ← Quaternion.coe_commutes r u⁻¹, mul_assoc, inv_mul_cancel₀ hu,
        mul_one]

/-- When $\mu \neq 0$, the Darboux transform $\hat{x}$ is also polarised for weights $m$. -/
theorem IsDiscreteDarbouxPair.isDiscretePolarisedCurve_right
    (h : IsDiscreteDarbouxPair G m μ x xHat) (hμ : μ ≠ 0) : IsDiscretePolarisedCurve G m xHat := by
  have hx := h.isDiscretePolarisedCurve_left
  refine isDiscretePolarisedCurve_iff.2 ⟨fun _ _ hadj ↦ hx.symm_weight hadj,
    fun _ _ hadj ↦ hx.weight_ne_zero hadj, fun _ _ hadj heq ↦ ?_⟩
  have hcr := h.quatCrossRatio_eq hadj
  rw [quatCrossRatio_def, heq, sub_self, mul_zero, zero_mul, ← Quaternion.coe_zero,
    Quaternion.coe_inj] at hcr; exact div_ne_zero hμ (hx.weight_ne_zero hadj) hcr.symm

/-- Symmetry of discrete Darboux pairs when $\mu \neq 0$. -/
theorem IsDiscreteDarbouxPair.symm (h : IsDiscreteDarbouxPair G m μ x xHat) (hμ : μ ≠ 0) :
    IsDiscreteDarbouxPair G m μ xHat x := by
  have hx := h.isDiscretePolarisedCurve_left
  refine isDiscreteDarbouxPair_iff.2 ⟨h.isDiscretePolarisedCurve_right hμ,
    fun k ↦ (h.ne_self k).symm, fun _ _ hadj ↦ h.param_ne_weight hadj, fun i j hadj ↦ ?_⟩
  have hji := h.quatCrossRatio_eq hadj.symm; rw [← hx.symm_weight hadj, quatCrossRatio_def] at hji
  set A := x i - x j; set B := x j - xHat j; set C := xHat j - xHat i; set D := xHat i - x i
  have hji' : A * (D⁻¹ * C * B⁻¹) = ((μ / m i j : ℝ) : ℍ[ℝ]) := by
    rw [show x j - x i = -A from (neg_sub _ _).symm, show x i - xHat i = -D from (neg_sub _ _).symm,
      show xHat i - xHat j = -C from (neg_sub _ _).symm,
      show xHat j - x j = -B from (neg_sub _ _).symm] at hji
    simpa only [inv_neg, mul_neg, neg_mul, neg_neg, mul_assoc] using hji
  have hstep : C * B⁻¹ * A * D⁻¹ = ((μ / m i j : ℝ) : ℍ[ℝ]) :=
    mul_comm_of_mul_eq_coe (inv_ne_zero (sub_ne_zero.2 (h.ne_self i)))
      (by simpa only [mul_assoc] using
        (mul_comm_of_mul_eq_coe (sub_ne_zero.2 (hx.ne_of_adj hadj)) hji'))
  rw [quatCrossRatio_def, show xHat i - xHat j = -C from (neg_sub _ _).symm,
    show xHat j - x j = -B from (neg_sub _ _).symm, show x j - x i = -A from (neg_sub _ _).symm,
    show x i - xHat i = -D from (neg_sub _ _).symm]
  simpa only [inv_neg, mul_neg, neg_mul, neg_neg] using hstep

/-- $(\mathrm{d}^\mu)^P$-parallelism $(\mathrm{d}^\mu)^P_{ji} L_i = L_j$ on every edge of $G$. -/
def IsDiscFlatConnParallel (G : SimpleGraph ι) (m : ι → ι → ℝ) (μ : ℝ) (x : ι → ℍ[ℝ])
    (hx : IsDiscretePolarisedCurve G m x) (hnondeg : ∀ i j, G.Adj i j → μ ≠ m i j)
    (L : ι → QuatProjLine) : Prop :=
  ∀ i j (hadj : G.Adj i j), discFlatConn (hx.symm_weight hadj) (hx.weight_ne_zero hadj)
    (hx.ne_of_adj hadj) (hnondeg i j hadj) (L i) = L j
theorem isDiscFlatConnParallel_def (G : SimpleGraph ι) (m : ι → ι → ℝ) (μ : ℝ) (x : ι → ℍ[ℝ])
    (hx : IsDiscretePolarisedCurve G m x) (hnondeg : ∀ i j, G.Adj i j → μ ≠ m i j)
    (L : ι → QuatProjLine) : IsDiscFlatConnParallel G m μ x hx hnondeg L =
      (∀ i j (hadj : G.Adj i j), discFlatConn (hx.symm_weight hadj) (hx.weight_ne_zero hadj)
        (hx.ne_of_adj hadj) (hnondeg i j hadj) (L i) = L j) := by rfl
@[simp, grind =] theorem isDiscFlatConnParallel_iff {hx : IsDiscretePolarisedCurve G m x}
    {hnondeg : ∀ i j, G.Adj i j → μ ≠ m i j} {L : ι → QuatProjLine} :
    IsDiscFlatConnParallel G m μ x hx hnondeg L ↔ ∀ i j (hadj : G.Adj i j),
      discFlatConn (hx.symm_weight hadj) (hx.weight_ne_zero hadj) (hx.ne_of_adj hadj)
        (hnondeg i j hadj) (L i) = L j := by rfl

private lemma discFlatConn_affineChartPt_eq_iff (hm_symm : m i j = m j i) (hm_ne : m i j ≠ 0)
    (hx_ne : x i ≠ x j) (hnondeg : μ ≠ m i j) :
    discFlatConn hm_symm hm_ne hx_ne hnondeg (affineChartPt (xHat i)) = affineChartPt (xHat j) ↔
      discDiff xHat i j = μ • ((xHat j - x j) * discDualForm m x i j * (xHat i - x i)) := by
  let g := discConnEquiv hm_symm hm_ne hx_ne hnondeg; let v := g (affineLift (xHat i))
  have hv_ne : v ≠ 0 := (LinearEquiv.map_ne_zero_iff g).2 (affineLift_ne_zero (xHat i))
  have hsub : v 0 - xHat j * v 1 =
      discDiff xHat i j - μ • ((xHat j - x j) * discDualForm m x i j * (xHat i - x i)) := by
    rw [show v 0 = xHat i + μ • (x j * (discDualForm m x i j * (xHat i - x i))) by
          simp [v, g, discEta_apply_eq_affineLift],
        show v 1 = 1 + μ • (discDualForm m x i j * (xHat i - x i)) by
          simp [v, g, discEta_apply_eq_affineLift],
        mul_add, mul_one, Algebra.mul_smul_comm, discDiff_apply, sub_mul (xHat j) (x j), sub_mul,
        smul_sub, mul_assoc (xHat j), mul_assoc (x j)]; abel
  rw [discFlatConn_apply, affineChartPt_def (xHat i), Projectivization.smul_mk]
  change Projectivization.mk ℍ[ℝ]ᵐᵒᵖ v hv_ne = affineChartPt (xHat j) ↔ _
  rw [mk_eq_affineChartPt_iff hv_ne]
  refine ⟨fun ⟨hv1_ne, hquot⟩ ↦ sub_eq_zero.1 (hsub ▸ sub_eq_zero.2 <| by
      rw [← hquot, mul_assoc, inv_mul_cancel₀ hv1_ne, mul_one]), fun hric ↦ ?_⟩
  have hv0_eq : v 0 = xHat j * v 1 := sub_eq_zero.1 (hsub.trans (sub_eq_zero.2 hric))
  have hv1_ne : v 1 ≠ 0 := fun hz ↦ hv_ne (funext <| Fin.forall_fin_two.2
    ⟨by simp [hv0_eq, hz], hz⟩)
  exact ⟨hv1_ne, by rw [hv0_eq, mul_assoc, mul_inv_cancel₀ hv1_ne, mul_one]⟩

/-- A pointwise distinct curve $\hat{x}$ with $\mu \neq m_{ij}$ forms a discrete Darboux pair with
$x$ iff $\hat{L}_i = \psi(\hat{x}_i)\mathbb{H}$ is $(\mathrm{d}^\mu)^P$-parallel. -/
theorem isDiscreteDarbouxPair_iff_isDiscFlatConnParallel (hx : IsDiscretePolarisedCurve G m x)
    (hdistinct : ∀ i, xHat i ≠ x i) (hnondeg : ∀ i j, G.Adj i j → μ ≠ m i j) :
    IsDiscreteDarbouxPair G m μ x xHat ↔
      IsDiscFlatConnParallel G m μ x hx hnondeg (fun i ↦ affineChartPt (xHat i)) := by
  rw [isDiscreteDarbouxPair_iff_riccati, isDiscFlatConnParallel_iff]
  exact ⟨fun h i j hadj ↦ (discFlatConn_affineChartPt_eq_iff (hx.symm_weight hadj)
      (hx.weight_ne_zero hadj) (hx.ne_of_adj hadj) (hnondeg i j hadj)).2 (h.2.2.2 i j hadj),
    fun hpar ↦ ⟨hx, hdistinct, hnondeg, fun i j hadj ↦
      (discFlatConn_affineChartPt_eq_iff (hx.symm_weight hadj) (hx.weight_ne_zero hadj)
        (hx.ne_of_adj hadj) (hnondeg i j hadj)).1 (hpar i j hadj)⟩⟩
/-- For any discrete Darboux pair, $\hat{L}_i = \psi(\hat{x}_i)\mathbb{H}$ is parallel. -/
theorem IsDiscreteDarbouxPair.isDiscFlatConnParallel (h : IsDiscreteDarbouxPair G m μ x xHat) :
    IsDiscFlatConnParallel G m μ x h.isDiscretePolarisedCurve_left
      (fun _ _ hadj ↦ h.param_ne_weight hadj) (fun i ↦ affineChartPt (xHat i)) :=
  (isDiscreteDarbouxPair_iff_isDiscFlatConnParallel h.isDiscretePolarisedCurve_left
    h.ne_self (fun _ _ hadj ↦ h.param_ne_weight hadj)).1 h
/-- On a graph with no isolated vertices, a polarised curve $\hat{x}$ with $\mu \neq m_{ij}$ forms
a Darboux pair with $x$ iff $\hat{L}_i = \psi(\hat{x}_i)\mathbb{H}$ is parallel. -/
theorem isDiscreteDarbouxPair_of_polarised_iff_isDiscFlatConnParallel
    (hno_iso : ∀ i, ∃ j, G.Adj i j) (hx : IsDiscretePolarisedCurve G m x)
    (hxHat : IsDiscretePolarisedCurve G m xHat) (hnondeg : ∀ i j, G.Adj i j → μ ≠ m i j) :
    IsDiscreteDarbouxPair G m μ x xHat ↔
      IsDiscFlatConnParallel G m μ x hx hnondeg (fun i ↦ affineChartPt (xHat i)) := by
  refine ⟨fun h ↦ h.isDiscFlatConnParallel, fun hpar ↦ ?_⟩
  have hdistinct (i : ι) (heq : xHat i = x i) : False := by
    obtain ⟨j, hadj⟩ := hno_iso i; have hstep := isDiscFlatConnParallel_iff.1 hpar i j hadj
    rw [heq, discFlatConn_affineChartPt_source, affineChartPt_inj] at hstep
    exact hxHat.ne_of_adj hadj (heq.trans hstep)
  exact (isDiscreteDarbouxPair_iff_isDiscFlatConnParallel hx hdistinct hnondeg).2 hpar
end DarbouxPairs

/-- Forward $\mathcal{D}^\mu$-parallel lift equations on $\mathbb{Z}$:
$\mathrm{d}a_{n, n+1} = -\mathrm{d}x_{n, n+1} b_n$ and
$\mathrm{d}b_{n, n+1} = -\mu\,\mathrm{d}x^d_{n, n+1} a_n$. -/
def IsDiscCalDParallelInt (m : ℤ → ℤ → ℝ) (μ : ℝ) (x a b : ℤ → ℍ[ℝ]) : Prop :=
  ∀ n : ℤ, discDiff a n (n + 1) = -(discDiff x n (n + 1) * b n) ∧
    discDiff b n (n + 1) = -(μ • (discDualForm m x n (n + 1) * a n))
theorem isDiscCalDParallelInt_def (m : ℤ → ℤ → ℝ) (μ : ℝ) (x a b : ℤ → ℍ[ℝ]) :
    IsDiscCalDParallelInt m μ x a b = (∀ n : ℤ,
      discDiff a n (n + 1) = -(discDiff x n (n + 1) * b n) ∧
        discDiff b n (n + 1) = -(μ • (discDualForm m x n (n + 1) * a n))) := by rfl
@[simp, grind =] theorem isDiscCalDParallelInt_iff {m : ℤ → ℤ → ℝ} {μ : ℝ} {x a b : ℤ → ℍ[ℝ]} :
    IsDiscCalDParallelInt m μ x a b ↔ ∀ n : ℤ,
      discDiff a n (n + 1) = -(discDiff x n (n + 1) * b n) ∧
        discDiff b n (n + 1) = -(μ • (discDualForm m x n (n + 1) * a n)) := by rfl
/-- `IsDiscCalDParallelInt` iff $\mathcal{D}^\mu_{n+1, n} \phi_n = \phi_{n+1}$. -/
theorem isDiscCalDParallelInt_iff_discCalDMap (m : ℤ → ℤ → ℝ) (μ : ℝ) (x a b : ℤ → ℍ[ℝ]) :
    IsDiscCalDParallelInt m μ x a b ↔
      ∀ n : ℤ, discCalDMap m μ x (n + 1) n ![a n, b n] = ![a (n + 1), b (n + 1)] := by
  have hstep {u v w : ℍ[ℝ]} : u - v = -w ↔ u + w = v :=
    ⟨fun h ↦ eq_of_sub_eq_zero ((by abel : u + w - v = (u - v) - (-w)).trans (sub_eq_zero.2 h)),
      fun h ↦ by rw [← h]; abel⟩
  rw [isDiscCalDParallelInt_iff]; refine forall_congr' fun n ↦ ?_
  rw [funext_iff, Fin.forall_fin_two]
  simp only [discCalDMap_apply_zero, discCalDMap_apply_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, discDiff_apply]; exact and_congr hstep hstep
/-- Reverse-edge action $\mathcal{D}^\mu_{n, n+1} \phi_{n+1} = (1 - \mu / m_{n, n+1}) \phi_n$. -/
theorem IsDiscCalDParallelInt.discCalDMap_pred {m : ℤ → ℤ → ℝ} {μ : ℝ} {x a b : ℤ → ℍ[ℝ]}
    (h : IsDiscCalDParallelInt m μ x a b) (hx : IsDiscretePolarisedCurve intLineGraph m x) (n : ℤ) :
    discCalDMap m μ x n (n + 1) ![a (n + 1), b (n + 1)] =
      (1 - μ / m n (n + 1)) • ![a n, b n] := by
  have hadj := intLineGraph_adj_succ n
  simpa only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
    (isDiscCalDParallelInt_iff_discCalDMap m μ x a b).1 h n] using LinearMap.congr_fun
      (discCalDMap_comp_swap μ (hx.symm_weight hadj) (hx.ne_of_adj hadj)) ![a n, b n]
/-- Passage from a $\mathcal{D}^\mu$-parallel step to Riccati for $T_k = a_k b_k^{-1}$. -/
theorem discDiff_mul_inv_of_discCalDParallel {ι : Type*} (m : ι → ι → ℝ) (μ : ℝ)
    (x a b : ι → ℍ[ℝ]) {i j : ι} (hb_i : b i ≠ 0) (hb_j : b j ≠ 0)
    (hda : discDiff a i j = -(discDiff x i j * b i))
    (hdb : discDiff b i j = -(μ • (discDualForm m x i j * a i))) :
    discDiff (fun k ↦ a k * (b k)⁻¹) i j =
      -discDiff x i j + μ • ((a j * (b j)⁻¹) * discDualForm m x i j * (a i * (b i)⁻¹)) := by
  rw [discDiff_apply, show -discDiff x i j = a i * (b i)⁻¹ - a j * (b i)⁻¹ by
      rw [← sub_mul, ← discDiff_apply, hda, neg_mul, mul_assoc, mul_inv_cancel₀ hb_i, mul_one],
    show μ • ((a j * (b j)⁻¹) * discDualForm m x i j * (a i * (b i)⁻¹)) =
        -(a j * (b j)⁻¹ - a j * (b i)⁻¹) by
      rw [show μ • ((a j * (b j)⁻¹) * discDualForm m x i j * (a i * (b i)⁻¹)) =
          -(a j * (b j)⁻¹ * (b i - b j) * (b i)⁻¹) by
        rw [← discDiff_apply b, hdb, mul_neg, neg_mul, neg_neg, Algebra.mul_smul_comm,
          Algebra.smul_mul_assoc]; simp only [mul_assoc]]
      rw [mul_sub, sub_mul, mul_assoc (a j * (b j)⁻¹) (b i), mul_inv_cancel₀ hb_i, mul_one,
        mul_assoc (a j) (b j)⁻¹, inv_mul_cancel₀ hb_j, mul_one]]; abel

private def buildB (F : ℤ → ℍ[ℝ]) : ℤ → ℍ[ℝ]
  | Int.ofNat k => Nat.rec 1 (fun n acc ↦ F n * acc) k
  | Int.negSucc k => Nat.rec 1 (fun n acc ↦ (F (-(n : ℤ) - 1))⁻¹ * acc) (k + 1)
private lemma buildB_ne_zero {F : ℤ → ℍ[ℝ]} (hF : ∀ n, F n ≠ 0) : ∀ n : ℤ, buildB F n ≠ 0
  | Int.ofNat k => Nat.rec one_ne_zero (fun n ih ↦ mul_ne_zero (hF n) ih) k
  | Int.negSucc k => Nat.rec (motive := fun m ↦ Nat.rec 1
      (fun n acc ↦ (F (-(n : ℤ) - 1))⁻¹ * acc) m ≠ 0)
      one_ne_zero (fun _ ih ↦ mul_ne_zero (inv_ne_zero (hF _)) ih) (k + 1)
private lemma buildB_succ {F : ℤ → ℍ[ℝ]} (hF : ∀ n, F n ≠ 0) :
    ∀ n : ℤ, buildB F (n + 1) = F n * buildB F n
  | Int.ofNat _ => rfl
  | Int.negSucc 0 => by
    change (1 : ℍ[ℝ]) = F (-1) * ((F (-1))⁻¹ * 1); rw [mul_one, mul_inv_cancel₀ (hF (-1))]
  | Int.negSucc (k + 1) => by
    have harg : Int.negSucc (k + 1) = -(((k + 1 : ℕ) : ℤ)) - 1 := by omega
    change buildB F (Int.negSucc k) =
      F (Int.negSucc (k + 1)) * ((F (-(((k + 1 : ℕ) : ℤ)) - 1))⁻¹ * buildB F (Int.negSucc k))
    rw [← harg, ← mul_assoc, mul_inv_cancel₀ (hF _), one_mul]

/-- Characterization of discrete Darboux pairs on `intLineGraph` via nowhere-vanishing
$\mathcal{D}^\mu$-parallel lifts $(a, b)$ with $\hat{x}_n = x_n + a_n b_n^{-1}$. -/
theorem isDiscreteDarbouxPair_intLine_iff_exists_discCalDParallel {m : ℤ → ℤ → ℝ} {μ : ℝ}
    {x xHat : ℤ → ℍ[ℝ]} (hx : IsDiscretePolarisedCurve intLineGraph m x)
    (hnondeg : ∀ i j, intLineGraph.Adj i j → μ ≠ m i j) :
    IsDiscreteDarbouxPair intLineGraph m μ x xHat ↔
      ∃ a b : ℤ → ℍ[ℝ], (∀ n, a n ≠ 0) ∧ (∀ n, b n ≠ 0) ∧
        IsDiscCalDParallelInt m μ x a b ∧ ∀ n, xHat n = x n + a n * (b n)⁻¹ := by
  constructor
  · intro hpair
    set T : ℤ → ℍ[ℝ] := fun n ↦ xHat n - x n
    set F : ℤ → ℍ[ℝ] := fun n ↦ 1 + (T (n + 1))⁻¹ * discDiff xHat n (n + 1)
    have hT_ne (n : ℤ) : T n ≠ 0 := sub_ne_zero.2 (hpair.ne_self n)
    have hF_ne (n : ℤ) : F n ≠ 0 := by
      rw [show F n = (T (n + 1))⁻¹ * (xHat n - x (n + 1)) by
        simp only [F, T, discDiff_apply]; rw [mul_sub, ← inv_mul_cancel₀ (hT_ne (n + 1)), mul_sub,
          mul_sub]; abel]
      exact mul_ne_zero (inv_ne_zero (hT_ne (n + 1)))
        (sub_ne_zero.2 (xHat_ne_x_adj_of_isDiscreteDarbouxPair hpair (intLineGraph_adj_succ n)))
    let b : ℤ → ℍ[ℝ] := buildB F; let a : ℤ → ℍ[ℝ] := fun n ↦ T n * b n
    have hb_ne : ∀ n, b n ≠ 0 := buildB_ne_zero hF_ne
    refine ⟨a, b, fun n ↦ mul_ne_zero (hT_ne n) (hb_ne n), hb_ne,
      isDiscCalDParallelInt_iff.2 fun n ↦ ?_, fun n ↦ ?_⟩
    · have hdb : discDiff b n (n + 1) = -(μ • (discDualForm m x n (n + 1) * a n)) := by
        rw [discDiff_apply, show b (n + 1) = F n * b n from buildB_succ hF_ne n]; dsimp only [F]
        rw [add_mul, one_mul, sub_add_eq_sub_sub, sub_self, zero_sub,
          hpair.discDiff_eq (intLineGraph_adj_succ n), Algebra.mul_smul_comm,
          Algebra.smul_mul_assoc]; simp only [T, a, ← mul_assoc]
        rw [inv_mul_cancel₀ (hT_ne (n + 1)), one_mul]
      refine ⟨?_, hdb⟩
      rw [show -(discDiff x n (n + 1) * b n) =
            (discDiff T n (n + 1) - μ • (T (n + 1) * discDualForm m x n (n + 1) * T n)) * b n by
          rw [hpair.discDiff_sub_eq (intLineGraph_adj_succ n), add_sub_cancel_right, neg_mul],
        sub_mul, discDiff_apply T, sub_mul, Algebra.smul_mul_assoc,
        show μ • (T (n + 1) * discDualForm m x n (n + 1) * T n * b n) =
            -(T (n + 1) * discDiff b n (n + 1)) by
          rw [hdb, mul_neg, neg_neg, Algebra.mul_smul_comm]; simp only [a, mul_assoc],
        sub_neg_eq_add, discDiff_apply b, mul_sub (T (n + 1)), discDiff_apply a]
      dsimp only [a]; abel
    · dsimp only [a, T]; rw [mul_assoc, mul_inv_cancel₀ (hb_ne n), mul_one, add_sub_cancel]
  · rintro ⟨a, b, ha_ne, hb_ne, hpar, hxHat⟩
    have hdistinct (n : ℤ) : xHat n ≠ x n := by
      rw [hxHat n, ne_eq, add_eq_left]; exact mul_ne_zero (ha_ne n) (inv_ne_zero (hb_ne n))
    rw [isDiscreteDarbouxPair_iff_isDiscFlatConnParallel hx hdistinct hnondeg,
      isDiscFlatConnParallel_iff]
    have hstep_fwd (n : ℤ) :
        discFlatConn (hx.symm_weight (intLineGraph_adj_succ n))
          (hx.weight_ne_zero (intLineGraph_adj_succ n)) (hx.ne_of_adj (intLineGraph_adj_succ n))
          (hnondeg n (n + 1) (intLineGraph_adj_succ n))
          (affineChartPt (xHat n)) = affineChartPt (xHat (n + 1)) := by
      have hcalD := (isDiscCalDParallelInt_iff_discCalDMap m μ x a b).1 hpar n
      have hgauge (k : ℤ) : curveGauge (x k) ![a k, b k] = affineLift (xHat k) <• b k := by
        rw [curveGauge_pair_of_ne_zero (x k) (a k) (hb_ne k), ← hxHat k]
      have hconn : discConnMap m μ x (n + 1) n (affineLift (xHat n) <• b n) =
          affineLift (xHat (n + 1)) <• b (n + 1) := by
        rw [← hgauge n, ← hgauge (n + 1), ← hcalD,
          ← curveGauge_comp_discCalDMap_comp_symm m μ x (n + 1) n]; simp [LinearMap.comp_apply]
      rw [discFlatConn_apply, affineChartPt_def (xHat n), Projectivization.smul_mk,
        affineChartPt_def (xHat (n + 1)), Projectivization.mk_eq_mk_iff']
      refine ⟨op (b (n + 1) * (b n)⁻¹), ?_⟩
      have hsmul := (discConnMap m μ x (n + 1) n).map_smul (op (b n)⁻¹)
        (affineLift (xHat n) <• b n)
      have hcancel : (affineLift (xHat n) <• b n) <• (b n)⁻¹ = affineLift (xHat n) := by
        rw [smul_smul, ← op_mul, mul_inv_cancel₀ (hb_ne n), op_one, one_smul]
      change affineLift (xHat (n + 1)) <• (b (n + 1) * (b n)⁻¹) =
        discConnMap m μ x (n + 1) n (affineLift (xHat n))
      rw [op_mul, ← smul_smul, ← hconn]; exact (hcancel ▸ hsmul).symm
    intro i j hadj; rcases (intLineGraph_adj_iff i j).1 hadj with rfl | rfl
    · exact hstep_fwd i
    · simpa only [Equiv.trans_apply, Equiv.refl_apply, hstep_fwd j] using
        Equiv.congr_fun (discFlatConn_trans_swap (hx.symm_weight (intLineGraph_adj_succ j))
          (hx.weight_ne_zero (intLineGraph_adj_succ j)) (hx.ne_of_adj (intLineGraph_adj_succ j))
          (hnondeg j (j + 1) (intLineGraph_adj_succ j))) (affineChartPt (xHat j))

/-! ### 5. Preservation of conformal $3$-spheres and $2$-spheres -/

section ConformalSpheres
variable {ι : Type*} {G : SimpleGraph ι} {m : ι → ι → ℝ} {μ : ℝ} {x xHat : ι → ℍ[ℝ]} {i j : ι}

/-- Hermitian-form scaling $(\mathrm{d}^\mu_{ji} v, \mathrm{d}^\mu_{ji} v)_M =
(1 - \mu / m_{ij}) (v, v)_M$ when $\psi(x_i), \psi(x_j)$ are $M$-isotropic. -/
theorem transformedHermForm_discConnMap_self
    (M : (Fin 2 → ℍ[ℝ]) ≃ₗ[ℍ[ℝ]ᵐᵒᵖ] (Fin 2 → ℍ[ℝ])) (μ : ℝ) (hm_ne : m i j ≠ 0)
    (hx_ne : x i ≠ x j) (hxi : transformedHermForm M (affineLift (x i)) (affineLift (x i)) = 0)
    (hxj : transformedHermForm M (affineLift (x j)) (affineLift (x j)) = 0) (v : Fin 2 → ℍ[ℝ]) :
    transformedHermForm M (discConnMap m μ x j i v) (discConnMap m μ x j i v) =
      (1 - μ / m i j) • transformedHermForm M v v := by
  set u_i := lineProj (x i) (x j) v; set u_j := lineProj (x j) (x i) v; set c := (m i j - μ) / m i j
  have hui : transformedHermForm M u_i u_i = 0 := by
    simp only [u_i, lineProj_apply, transformedHermForm_op_smul, hxi, mul_zero, zero_mul]
  have huj : transformedHermForm M u_j u_j = 0 := by
    simp only [u_j, lineProj_apply, transformedHermForm_op_smul, hxj, mul_zero, zero_mul]
  have hv_form : transformedHermForm M v v =
      transformedHermForm M u_i u_j + transformedHermForm M u_j u_i := by
    conv_lhs => rw [show v = u_i + u_j by
      simpa [u_i, u_j] using (LinearMap.congr_fun (lineProj_add_lineProj hx_ne) v).symm]
    rw [transformedHermForm_add_left, transformedHermForm_add_right,
      transformedHermForm_add_right, hui, huj, zero_add, add_zero]
  rw [show discConnMap m μ x j i v = u_i + u_j <• (c : ℍ[ℝ]) by
      simpa only [LinearMap.add_apply, LinearMap.smul_apply, u_i, u_j, c, real_smul_eq_op_smul]
        using LinearMap.congr_fun (discConnMap_eq_lineProj_add μ hm_ne hx_ne) v,
    transformedHermForm_add_left, transformedHermForm_add_right, transformedHermForm_add_right, hui,
    transformedHermForm_op_smul, huj, mul_zero, zero_mul, add_zero, zero_add,
    transformedHermForm_op_smul_right, transformedHermForm_op_smul_left, Quaternion.star_coe,
    Quaternion.mul_coe_eq_smul, Quaternion.coe_mul_eq_smul, ← smul_add, ← hv_form,
    show c = 1 - μ / m i j by simp only [c, sub_div, div_self hm_ne]]

private lemma propagate_on_connected (hG : G.Connected) {P : ι → Prop}
    (hstep : ∀ {i j}, G.Adj i j → P i → P j) : (∀ i, P i) ↔ ∃ i₀, P i₀ := by
  refine ⟨fun h ↦ let ⟨i₀⟩ := hG.nonempty; ⟨i₀, h i₀⟩, fun ⟨i₀, hi₀⟩ i ↦ ?_⟩
  have hrel := (G.reachable_iff_reflTransGen i₀ i).1 (hG i₀ i)
  induction hrel with | refl => exact hi₀ | tail _ hadj ih => exact hstep hadj ih

/-- On a connected graph $G$, a $(\mathrm{d}^\mu)^P$-parallel transform $\hat{x}$ of a curve $x$ in
a conformal $3$-sphere $S$ lies in $S$ everywhere iff $\hat{x}_{i_0} \in S$ at one vertex. -/
theorem discrete_darboux_mem_conformalThreeSphere_iff (hG : G.Connected)
    {S : Set QuatProjLine} (hS : IsConformalThreeSphere S) (hx : IsDiscretePolarisedCurve G m x)
    (hx_S : ∀ i, affineChartPt (x i) ∈ S) (hnondeg : ∀ i j, G.Adj i j → μ ≠ m i j)
    (hpar : IsDiscFlatConnParallel G m μ x hx hnondeg (fun i ↦ affineChartPt (xHat i))) :
    (∀ i, affineChartPt (xHat i) ∈ S) ↔ ∃ i₀, affineChartPt (xHat i₀) ∈ S := by
  rcases (isConformalThreeSphere_iff S).1 hS with ⟨M, rfl⟩
  have hiso (y : ℍ[ℝ]) (hy : affineChartPt y ∈ {p | transformedHermForm M p.rep p.rep = 0}) :
      transformedHermForm M (affineLift y) (affineLift y) = 0 := by
    rw [affineChartPt_def] at hy
    exact (mk_mem_zeroLocus_transformedHermForm_iff M (affineLift_ne_zero y)).1 hy
  refine propagate_on_connected hG fun {i j} hadj hi ↦ ?_
  rw [← isDiscFlatConnParallel_iff.1 hpar i j hadj, discFlatConn_apply, affineChartPt_def (xHat i),
    Projectivization.smul_mk, mk_mem_zeroLocus_transformedHermForm_iff]
  change transformedHermForm M (discConnMap m μ x j i (affineLift (xHat i)))
    (discConnMap m μ x j i (affineLift (xHat i))) = 0
  rw [transformedHermForm_discConnMap_self M μ (hx.weight_ne_zero hadj) (hx.ne_of_adj hadj)
    (hiso _ (hx_S i)) (hiso _ (hx_S j)), hiso _ hi, smul_zero]

/-- On a connected graph $G$, a $(\mathrm{d}^\mu)^P$-parallel transform $\hat{x}$ of a curve $x$ in
a conformal $2$-sphere $S$ lies in $S$ everywhere iff $\hat{x}_{i_0} \in S$ at one vertex. -/
theorem discrete_darboux_mem_conformalTwoSphere_iff (hG : G.Connected)
    {S : Set QuatProjLine} (hS : IsConformalTwoSphere S) (hx : IsDiscretePolarisedCurve G m x)
    (hx_S : ∀ i, affineChartPt (x i) ∈ S) (hnondeg : ∀ i j, G.Adj i j → μ ≠ m i j)
    (hpar : IsDiscFlatConnParallel G m μ x hx hnondeg (fun i ↦ affineChartPt (xHat i))) :
    (∀ i, affineChartPt (xHat i) ∈ S) ↔ ∃ i₀, affineChartPt (xHat i₀) ∈ S := by
  obtain ⟨S₁, S₂, hS₁, hS₂, rfl⟩ := exists_inter_conformalThreeSpheres_of_isConformalTwoSphere hS
  exact ⟨fun h ↦ let ⟨i₀⟩ := hG.nonempty; ⟨i₀, h i₀⟩, fun ⟨i₀, hi₀₁, hi₀₂⟩ i ↦
    ⟨(discrete_darboux_mem_conformalThreeSphere_iff hG hS₁ hx (fun k ↦ (hx_S k).1) hnondeg
        hpar).2 ⟨i₀, hi₀₁⟩ i, (discrete_darboux_mem_conformalThreeSphere_iff hG hS₂ hx
        (fun k ↦ (hx_S k).2) hnondeg hpar).2 ⟨i₀, hi₀₂⟩ i⟩⟩
end ConformalSpheres
end Papers.arxiv_2307_02649
