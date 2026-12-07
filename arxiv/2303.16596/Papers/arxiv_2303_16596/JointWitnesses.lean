module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remco van der Hofstad, Manish Pandey,
   "Connectivity of random graphs after centrality-based vertex removal", arXiv:2303.16596,
   https://arxiv.org/abs/2303.16596, DOI: https://doi.org/10.1017/jpr.2023.106. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16596.CentralityRemovalCounterexamples
public import Papers.arxiv_2303_16596.StochasticOrderComparison
public import Papers.arxiv_2303_16596.TopBottomGiantAsymptotics

import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Unconditional Non-Degenerate Joint-Hypothesis Witnesses

Unconditional non-degenerate witnesses verifying joint satisfiability of the hypotheses across all
main theorems of Remco van der Hofstad and Manish Pandey, *Connectivity of random graphs after
centrality-based vertex removal* (`arXiv:2303.16596v1`):

- `local_centrality_joint_witness`: proved strictly under standard Lean axioms (`[propext,
  Classical.choice, Quot.sound]`); constructs $4(n+1)$-vertex multigraphs simultaneously satisfying
  local convergence in probability, local weak convergence, strictly partial survival
  $0 < \mu(R \le 1) = 1/4 < 1$, and the conclusions of Theorem A.1, Corollary A.1, and Corollary
  A.2.
- `configuration_model_joint_hypothesis_witness`: proved strictly under standard Lean axioms (zero
  megatheorems); constructs growing finite vertex sets $V_n = \mathrm{Fin}(8(n+1))$, regular
  even-sum degree sequences $d_1, d_2$, non-degenerate positive-degree distributions $p_1 =
  \frac{1}{4}\delta_1 + \frac{3}{4}\delta_3 \preccurlyeq_{\mathrm{st}} p_2 = \frac{1}{8}\delta_1 +
  \frac{7}{8}\delta_3$, and distinct supercritical $(3/8)$-sequences $r' \preccurlyeq_{p_1} r$
  simultaneously satisfying every hypothesis of Theorem A.2, Corollary A.3
  (`0 < barAlphaCrit p₁ < underAlphaCrit p₁ < 1`), Theorem A.4, and Theorem A.6.
- `configuration_model_joint_asymptotics_witness`: instantiates the end-to-end asymptotic giant
  theorems (Theorem A.2, Corollary A.3 on empirical quantiles, and Theorem A.6) on the witness
  above.
-/

public section

namespace Papers.arxiv_2303_16596

open BoundedContinuousFunction Filter Finset Graph MeasureTheory ProbabilityTheory
open ProbabilityTheory.ConfigurationModel
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Section A.2.1 Joint Witness (Local Centrality Removal) -/

private def witnessLocalAdj (n : ℕ) (u v : Fin (n + 1) ⊕ (Fin (n + 1) × Fin 3)) : Prop :=
  match u, v with
  | .inr (i, a), .inr (j, b) => i = j ∧ a ≠ b
  | _, _ => False

private def witnessLocalSimpleGraph (n : ℕ) :
    SimpleGraph (Fin (n + 1) ⊕ (Fin (n + 1) × Fin 3)) where
  Adj := witnessLocalAdj n
  symm := ⟨fun u v h ↦ by
    rcases u with _ | ⟨i, a⟩ <;> rcases v with _ | ⟨j, b⟩
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h ↦ by rcases u with _ | ⟨_, _⟩ <;> simp [witnessLocalAdj] at h⟩

private lemma witnessLocalGraph_isLink (n : ℕ)
    {e : Sym2 (Fin (n + 1) ⊕ (Fin (n + 1) × Fin 3))}
    {u v : Fin (n + 1) ⊕ (Fin (n + 1) × Fin 3)} :
    (Graph.ofSimpleGraph (witnessLocalSimpleGraph n)).IsLink e u v ↔
      e = s(u, v) ∧ witnessLocalAdj n u v := by
  rw [Graph.ofSimpleGraph_isLink]
  refine ⟨fun ⟨he, h⟩ ↦ ⟨he, ?_⟩, fun ⟨he, h⟩ ↦ ⟨he, ?_⟩⟩
  · subst he; rw [SimpleGraph.mem_edgeSet] at h; exact h
  · subst he; rw [SimpleGraph.mem_edgeSet]; exact h

private noncomputable def witnessUniformMeasure (n : ℕ) : Measure (Fin (n + 2)) :=
  (PMF.ofFinset (fun _ : Fin (n + 2) ↦ ((n + 2 : ℕ) : ℝ≥0∞)⁻¹) Finset.univ
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact ENNReal.mul_inv_cancel (by positivity) (ENNReal.natCast_ne_top _))
    (fun _ h ↦ absurd (Finset.mem_univ _) h)).toMeasure

private instance instIsProbabilityMeasureWitnessUniform (n : ℕ) :
    IsProbabilityMeasure (witnessUniformMeasure n) :=
  PMF.toMeasure.isProbabilityMeasure _

/-- **Unconditional non-degenerate joint-hypothesis witness for Section A.2.1** (proved under
standard Lean axioms): explicit sequence of finite nonempty multigraphs $G_n$ on $4(n+1)$ vertices
($(n+1)$ isolated vertices of degree $0$ and $(n+1)$ triangles $K_3$ of degree $2$) under
`degreeStrictlyLocalCentrality` at threshold $r = 1$, simultaneously satisfying local convergence
in probability, local weak convergence, strictly partial survival $0 < \mu(R \le 1) = 1/4 < 1$, and
the conclusions of Theorem A.1, Corollary A.1, and Corollary A.2. -/
theorem local_centrality_joint_witness :
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n)) (P : ∀ n, Measure (Ω n))
      (_ : ∀ n, IsProbabilityMeasure (P n)) (α β : ℕ → Type) (G : ∀ n, Ω n → Graph (α n) (β n))
      (hloc : ∀ n ω, (G n ω).IsLocallyFinite) (μ : ProbabilityMeasure RootedMultigraphClass),
      let R := degreeStrictlyLocalCentrality.{0, 0}
      (∀ n ω, V(G n ω).Finite ∧ V(G n ω).Nonempty) ∧
      (∀ M : ℕ, ∀ᶠ n in atTop, ∀ ω, M ≤ Nat.card V(G n ω)) ∧
      TendstoLocallyInProb P G hloc μ ∧
      TendstoLocallyWeakly P G hloc μ ∧
      (μ : Measure RootedMultigraphClass).real {x | R.evalClassUniv x ≤ 1} = 1 / 4 ∧
      0 < (μ : Measure RootedMultigraphClass).real {x | R.evalClassUniv x ≤ 1} ∧
      (μ : Measure RootedMultigraphClass).real {x | R.evalClassUniv x ≤ 1} < 1 ∧
      TendstoLocallyInProb P (fun n ω ↦ killedGraph (G n ω) R 1)
        (fun n ω ↦ killedGraph_isLocallyFinite (hloc n ω) R 1) (killedCondLimitMeasure R 1 μ) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω |
        ((killedGraph (G n ω) R 1).maxComponentCard : ℝ) / (Nat.card V(G n ω) : ℝ) ≤
          (μ : Measure RootedMultigraphClass).real
            {x | R.evalClassUniv x ≤ 1 ∧
              RootedMultigraphClass.componentENCard (killedClassSurv R 1 x) = ⊤} + ε})
        atTop (𝓝 1)) ∧
      Tendsto (fun n ↦ ∫ ω, ((killedGraph (G n ω) R 1).componentCount : ℝ) /
          (Nat.card V(G n ω) : ℝ) ∂P n) atTop
        (𝓝 (∫ x, pullbackKilledZeroBCF R 1 RootedMultigraphClass.invComponentCardBCF x
          ∂(μ : Measure RootedMultigraphClass))) := by
  classical
  let α : ℕ → Type := fun n ↦ Fin (n + 1) ⊕ (Fin (n + 1) × Fin 3)
  let β : ℕ → Type := fun n ↦ Sym2 (α n)
  let G : ∀ n : ℕ, Fin (n + 2) → Graph (α n) (β n) :=
    fun n _ ↦ Graph.ofSimpleGraph (witnessLocalSimpleGraph n)
  let hloc : ∀ n ω, (G n ω).IsLocallyFinite :=
    fun n _ ↦ Graph.IsLocallyFinite.of_finite_edgeSet _
  let k1G : Graph (Fin 1) (Sym2 (Fin 1)) := Graph.ofSimpleGraph (⊥ : SimpleGraph (Fin 1))
  let k3G : Graph (Fin 3) (Sym2 (Fin 3)) := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))
  let μ₁ := rootedComponentClass k1G (Graph.IsLocallyFinite.of_finite_edgeSet _) 0
    (Graph.vertexSet_ofSimpleGraph _ ▸ Set.mem_univ 0)
  let μ₃ := rootedComponentClass k3G (Graph.IsLocallyFinite.of_finite_edgeSet _) 0
    (Graph.vertexSet_ofSimpleGraph _ ▸ Set.mem_univ 0)
  have h14 : (1 / 4 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
  have h34 : (3 / 4 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
  let μ : ProbabilityMeasure RootedMultigraphClass :=
    ⟨(1 / 4 : ℝ≥0∞) • Measure.dirac μ₁ + (3 / 4 : ℝ≥0∞) • Measure.dirac μ₃,
      isProbabilityMeasure_iff.mpr (by
        simp only [FunLike.coe_add, Pi.add_apply, smul_apply,
          Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
          smul_eq_mul, mul_one]
        rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨h14, h34⟩)
          ENNReal.one_ne_top, ENNReal.toReal_add h14 h34]
        norm_num)⟩
  have hfin : ∀ n (ω : Fin (n + 2)), V(G n ω).Finite := fun n _ ↦ by
    dsimp [G]; rw [Graph.vertexSet_ofSimpleGraph]; exact Set.finite_univ
  have hne : ∀ n (ω : Fin (n + 2)), V(G n ω).Nonempty := fun n _ ↦ by
    dsimp [G]; rw [Graph.vertexSet_ofSimpleGraph]; exact ⟨.inl 0, Set.mem_univ _⟩
  have hcard_eq : ∀ n (ω : Fin (n + 2)), Nat.card V(G n ω) = 4 * (n + 1) := fun n _ ↦ by
    dsimp [G, α]; rw [Graph.vertexSet_ofSimpleGraph]; simp; omega
  have hcard : ∀ M : ℕ, ∀ᶠ n in atTop, ∀ ω : Fin (n + 2), M ≤ Nat.card V(G n ω) := fun M ↦ by
    filter_upwards [eventually_ge_atTop M] with n hn ω
    rw [hcard_eq n ω]; omega
  have hcls₁ : ∀ n (i : Fin (n + 1)) (hv : (.inl i : α n) ∈ V(G n 0)),
      rootedComponentClass (G n 0) (hloc n 0) (.inl i) hv = μ₁ := fun n i hv ↦ by
    rw [rootedComponentClass_eq_iff, isRootedMultigraphIso_def]
    have hV_comp : V(((G n 0).connectedComponentOf (.inl i) hv).1) = {.inl i} :=
      Set.Subset.antisymm (fun w hw ↦ by
        rw [mem_vertexSet_connectedComponentOf_iff] at hw
        refine hw.elim fun p ↦ ?_
        suffices hreach : ∀ {u v : α n}, (G n 0).Walk u v → u = .inl i → v = .inl i from
          hreach p rfl
        intro u v q; induction q with
        | nil => exact id
        | @cons _ y _ _ h _ _ =>
          rintro rfl
          dsimp [G] at h; rw [witnessLocalGraph_isLink] at h
          rcases y with _ | ⟨_, _⟩ <;> simp [witnessLocalAdj] at h)
        (Set.singleton_subset_iff.mpr
          (by rw [mem_vertexSet_connectedComponentOf_iff]; exact .refl hv))
    have hk1_mem : (0 : Fin 1) ∈ V(k1G) := Graph.vertexSet_ofSimpleGraph _ ▸ Set.mem_univ 0
    have hVk1 : V((k1G.connectedComponentOf 0 hk1_mem).1) = {0} :=
      Set.Subset.antisymm (fun x _ ↦ Set.mem_singleton_of_eq (Subsingleton.elim x 0))
        (Set.singleton_subset_iff.mpr
          (by rw [mem_vertexSet_connectedComponentOf_iff]; exact .refl hk1_mem))
    have hself1 : (.inl i : α n) ∈ V(((G n 0).connectedComponentOf (.inl i) hv).1) := by
      rw [mem_vertexSet_connectedComponentOf_iff]; exact .refl hv
    have hself0 : (0 : Fin 1) ∈ V((k1G.connectedComponentOf 0 hk1_mem).1) := by
      rw [mem_vertexSet_connectedComponentOf_iff]; exact .refl hk1_mem
    let f0 : V(((G n 0).connectedComponentOf (.inl i) hv).1) ≃
        V((k1G.connectedComponentOf 0 hk1_mem).1) :=
      { toFun := fun _ ↦ ⟨0, hself0⟩
        invFun := fun _ ↦ ⟨.inl i, hself1⟩
        left_inv := fun x ↦ Subtype.ext (by
          have hx : x.1 ∈ ({.inl i} : Set (α n)) := by rw [← hV_comp]; exact x.2
          exact (Set.mem_singleton_iff.mp hx).symm)
        right_inv := fun y ↦ Subtype.ext (Subsingleton.elim _ _) }
    refine ⟨hself1, hself0, f0, rfl, fun x y ↦ ?_⟩
    have hx : x.1 = .inl i := Set.mem_singleton_iff.mp (by rw [← hV_comp]; exact x.2)
    have hy : y.1 = .inl i := Set.mem_singleton_iff.mp (by rw [← hV_comp]; exact y.2)
    have hm1 : ((G n 0).connectedComponentOf (.inl i) hv).1.edgeMultiplicity x.1 y.1 = 0 := by
      rw [isInducedSubgraph_edgeMultiplicity_eq
        ((G n 0).connectedComponentOf (.inl i) hv).2.isInducedSubgraph x.2 y.2, hx, hy,
        edgeMultiplicity_def]
      have hem : (G n 0).linkEdgeSet (.inl i) (.inl i) = ∅ := by
        ext e; simp [mem_linkEdgeSet_iff, G]
      rw [hem, Set.ncard_empty]
    have hm2 : (k1G.connectedComponentOf 0 hk1_mem).1.edgeMultiplicity (f0 x).1 (f0 y).1 = 0 := by
      rw [isInducedSubgraph_edgeMultiplicity_eq
        (k1G.connectedComponentOf 0 hk1_mem).2.isInducedSubgraph (f0 x).2 (f0 y).2,
        edgeMultiplicity_def]
      have hem : k1G.linkEdgeSet (f0 x).1 (f0 y).1 = ∅ := by
        ext e; simp [mem_linkEdgeSet_iff, k1G]
      rw [hem, Set.ncard_empty]
    exact hm1.trans hm2.symm
  have hcls₃ : ∀ n (i : Fin (n + 1)) (a : Fin 3) (hv : (.inr (i, a) : α n) ∈ V(G n 0)),
      rootedComponentClass (G n 0) (hloc n 0) (.inr (i, a)) hv = μ₃ := fun n i a hv ↦ by
    rw [rootedComponentClass_eq_iff, isRootedMultigraphIso_def]
    have hV_comp : V(((G n 0).connectedComponentOf (.inr (i, a)) hv).1) =
        Set.range (fun b : Fin 3 ↦ (.inr (i, b) : α n)) := Set.Subset.antisymm
      (fun w hw ↦ by
        rw [mem_vertexSet_connectedComponentOf_iff] at hw
        refine hw.elim fun p ↦ ?_
        suffices hreach : ∀ {u v : α n}, (G n 0).Walk u v →
            u ∈ Set.range (fun b : Fin 3 ↦ (.inr (i, b) : α n)) →
            v ∈ Set.range (fun b : Fin 3 ↦ (.inr (i, b) : α n)) from hreach p ⟨a, rfl⟩
        intro u v q; induction q with
        | nil => exact id
        | @cons x y z _ hlink _ ih =>
          rintro ⟨b, rfl⟩
          dsimp [G] at hlink; rw [witnessLocalGraph_isLink] at hlink
          rcases y with _ | ⟨j, c⟩
          · simp [witnessLocalAdj] at hlink
          · exact ih ⟨c, by simp [hlink.2.1]⟩)
      (by
        rintro _ ⟨b, rfl⟩
        rw [mem_vertexSet_connectedComponentOf_iff]
        by_cases hab : a = b
        · subst hab; exact .refl hv
        · have hadj : (G n 0).IsLink s(.inr (i, a), .inr (i, b)) (.inr (i, a)) (.inr (i, b)) := by
            dsimp [G]; rw [witnessLocalGraph_isLink]
            exact ⟨rfl, rfl, hab⟩
          exact hadj.reachable)
    have hk3_mem : (0 : Fin 3) ∈ V(k3G) := Graph.vertexSet_ofSimpleGraph _ ▸ Set.mem_univ 0
    have hVk3 : V((k3G.connectedComponentOf 0 hk3_mem).1) = Set.univ :=
      Set.eq_univ_of_forall fun b ↦ by
        rw [mem_vertexSet_connectedComponentOf_iff]
        by_cases hb : b = 0
        · subst hb; exact .refl hk3_mem
        · have hadj : k3G.IsLink s(0, b) 0 b := by
            simp [k3G, Graph.ofSimpleGraph_isLink, Ne.symm hb]
          exact hadj.reachable
    have hv_mem (v : α n)
        (hvm : v ∈ V(((G n 0).connectedComponentOf (.inr (i, a)) hv).1)) :
        ∃ b : Fin 3, (.inr (i, b) : α n) = v := by
      rwa [hV_comp] at hvm
    let hx_mem (z : V(((G n 0).connectedComponentOf (.inr (i, a)) hv).1)) :
        ∃ b : Fin 3, (.inr (i, b) : α n) = z.1 := hv_mem z.1 z.2
    have hy_mem (b : Fin 3) :
        (.inr (i, b) : α n) ∈ V(((G n 0).connectedComponentOf (.inr (i, a)) hv).1) := by
      rw [hV_comp]; exact ⟨b, rfl⟩
    have hk3_all (b : Fin 3) : b ∈ V((k3G.connectedComponentOf 0 hk3_mem).1) := by
      rw [hVk3]; trivial
    let φ : V(((G n 0).connectedComponentOf (.inr (i, a)) hv).1) ≃
        V((k3G.connectedComponentOf 0 hk3_mem).1) :=
      { toFun := fun x ↦ ⟨Equiv.swap 0 a (Classical.choose (hx_mem x)), hk3_all _⟩
        invFun := fun y ↦ ⟨.inr (i, Equiv.swap 0 a y.1), hy_mem _⟩
        left_inv := fun x ↦ by
          have hb : (.inr (i, Classical.choose (hx_mem x)) : α n) = x.1 :=
            Classical.choose_spec (hx_mem x)
          exact Subtype.ext (by simp [Equiv.swap_apply_self, hb])
        right_inv := fun y ↦ by
          have hinj : Function.Injective (fun b : Fin 3 ↦ (.inr (i, b) : α n)) :=
            fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2
          have hc : Classical.choose
              (hx_mem ⟨.inr (i, Equiv.swap 0 a y.1), hy_mem (Equiv.swap 0 a y.1)⟩) =
              Equiv.swap 0 a y.1 :=
            hinj (Classical.choose_spec
              (hx_mem ⟨.inr (i, Equiv.swap 0 a y.1), hy_mem (Equiv.swap 0 a y.1)⟩))
          exact Subtype.ext (by dsimp; rw [hc, Equiv.swap_apply_self]) }
    have hselfG : (.inr (i, a) : α n) ∈ V(((G n 0).connectedComponentOf (.inr (i, a)) hv).1) :=
      hy_mem a
    have hselfK : (0 : Fin 3) ∈ V((k3G.connectedComponentOf 0 hk3_mem).1) := hk3_all 0
    refine ⟨hselfG, hselfK, φ, ?_, fun x y ↦ ?_⟩
    · have hinj : Function.Injective (fun b : Fin 3 ↦ (.inr (i, b) : α n)) :=
        fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2
      have hc : Classical.choose (hx_mem ⟨.inr (i, a), hselfG⟩) = a :=
        hinj (Classical.choose_spec (hx_mem ⟨.inr (i, a), hselfG⟩))
      exact Subtype.ext (by dsimp [φ]; rw [hc, Equiv.swap_apply_right])
    · let bx := Classical.choose (hx_mem x)
      let by_ := Classical.choose (hx_mem y)
      have hbx : (.inr (i, bx) : α n) = x.1 := Classical.choose_spec (hx_mem x)
      have hby : (.inr (i, by_) : α n) = y.1 := Classical.choose_spec (hx_mem y)
      have hφx : (φ x).1 = Equiv.swap 0 a bx := rfl
      have hφy : (φ y).1 = Equiv.swap 0 a by_ := rfl
      have h1 : ((G n 0).connectedComponentOf (.inr (i, a)) hv).1.edgeMultiplicity x.1 y.1 =
          if bx = by_ then 0 else 1 := by
        rw [isInducedSubgraph_edgeMultiplicity_eq
          ((G n 0).connectedComponentOf (.inr (i, a)) hv).2.isInducedSubgraph x.2 y.2,
          ← hbx, ← hby, edgeMultiplicity_def]
        by_cases heq : bx = by_
        · simp only [heq, ↓reduceIte]
          have hem : (G n 0).linkEdgeSet (.inr (i, by_)) (.inr (i, by_)) = ∅ := by
            ext e; simp [mem_linkEdgeSet_iff, G]
          rw [hem, Set.ncard_empty]
        · simp only [heq, ↓reduceIte]
          have hs : (G n 0).linkEdgeSet (.inr (i, bx)) (.inr (i, by_)) =
              {s(.inr (i, bx), .inr (i, by_))} := by
            ext e; rw [mem_linkEdgeSet_iff]; dsimp [G]
            rw [witnessLocalGraph_isLink, Set.mem_singleton_iff]
            exact ⟨And.left, fun he ↦ ⟨he, rfl, heq⟩⟩
          rw [hs, Set.ncard_singleton]
      have h2 : (k3G.connectedComponentOf 0 hk3_mem).1.edgeMultiplicity (φ x).1 (φ y).1 =
          if bx = by_ then 0 else 1 := by
        rw [isInducedSubgraph_edgeMultiplicity_eq
          (k3G.connectedComponentOf 0 hk3_mem).2.isInducedSubgraph (φ x).2 (φ y).2,
          hφx, hφy, edgeMultiplicity_def]
        by_cases heq : bx = by_
        · simp only [heq, ↓reduceIte]
          have hem : k3G.linkEdgeSet (Equiv.swap 0 a by_) (Equiv.swap 0 a by_) = ∅ := by
            ext e; simp [mem_linkEdgeSet_iff, k3G]
          rw [hem, Set.ncard_empty]
        · simp only [heq, ↓reduceIte]
          have hsw_ne : Equiv.swap 0 a bx ≠ Equiv.swap 0 a by_ :=
            (Equiv.swap 0 a).injective.ne heq
          have hs : k3G.linkEdgeSet (Equiv.swap 0 a bx) (Equiv.swap 0 a by_) =
              {s(Equiv.swap 0 a bx, Equiv.swap 0 a by_)} := by
            ext e; rw [mem_linkEdgeSet_iff]; dsimp [k3G]
            rw [Graph.ofSimpleGraph_isLink, Set.mem_singleton_iff]
            refine ⟨And.left, fun he ↦ ⟨he, ?_⟩⟩
            subst he; rw [SimpleGraph.mem_edgeSet]; exact hsw_ne
          rw [hs, Set.ncard_singleton]
      rw [h1, h2]
  have havg : ∀ n (f : RootedMultigraphClass → ℝ),
      (G n 0).empiricalRootedAvg (hloc n 0) f = (1 / 4 : ℝ) * f μ₁ + (3 / 4 : ℝ) * f μ₃ := by
    intro n f
    let e : α n ≃ V(G n 0) :=
      ⟨fun v ↦ ⟨v, by simp [G, Graph.vertexSet_ofSimpleGraph]⟩, Subtype.val,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    have : Finite V(G n 0) := (hfin n 0).to_subtype
    have : Fintype V(G n 0) := Fintype.ofFinite _
    have heval (x : α n) :
        f (rootedComponentClass (G n 0) (hloc n 0) (e x).1 (e x).2) =
          match x with | .inl _ => f μ₁ | .inr _ => f μ₃ := by
      rcases x with j | ⟨j, b⟩
      · exact congrArg f (hcls₁ n j _)
      · exact congrArg f (hcls₃ n j b _)
    rw [empiricalRootedAvg_def, hcard_eq n 0, ← e.tsum_eq]
    dsimp [α] at heval ⊢
    rw [tsum_fintype]
    simp_rw [heval]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hn]
  have hint_μ : ∀ f : RootedMultigraphClass →ᵇ ℝ,
      ∫ x, f x ∂(μ : Measure RootedMultigraphClass) = (1 / 4 : ℝ) * f μ₁ + (3 / 4 : ℝ) * f μ₃ := by
    intro f
    dsimp [μ]
    rw [integral_add_measure ((integrable_dirac eNorm_lt_top).smul_measure h14)
        ((integrable_dirac eNorm_lt_top).smul_measure h34),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      smul_eq_mul, smul_eq_mul]
    simp [ENNReal.toReal_div]
  have hprob : TendstoLocallyInProb witnessUniformMeasure G hloc μ := by
    rw [tendstoLocallyInProb_iff]; intro r _ z ε hε
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
    have hval : (G n 0).ballRootedProp (hloc n 0) r z =
        (μ : Measure RootedMultigraphClass).real {x | RootedMultigraphClass.ball r x = z} := by
      rw [ballRootedProp_def, havg, ← RootedMultigraphClass.integral_ballIndicatorBCF, hint_μ]
    have hem : {ω : Fin (n + 2) | ε ≤ |(G n ω).ballRootedProp (hloc n ω) r z -
        (μ : Measure RootedMultigraphClass).real {x | RootedMultigraphClass.ball r x = z}|} =
        ∅ := by
      ext ω
      change ε ≤ |(G n 0).ballRootedProp (hloc n 0) r z -
        (μ : Measure RootedMultigraphClass).real {x | RootedMultigraphClass.ball r x = z}| ↔
        False
      simp [hval, not_le_of_gt hε]
    dsimp only; rw [hem, measureReal_empty]
  have hweak : TendstoLocallyWeakly witnessUniformMeasure G hloc μ :=
    hprob.tendstoLocallyWeakly_of_countable hfin hne
  let R := degreeStrictlyLocalCentrality.{0, 0}
  have hdeg₁ : R.evalClassUniv μ₁ = 0 := by
    dsimp [R, μ₁]; rw [StrictlyLocalCentrality.evalClassUniv_rootedComponentClass,
      degreeStrictlyLocalCentrality_eval, Graph.degree_ofSimpleGraph, SimpleGraph.bot_degree]; simp
  have hdeg₃ : R.evalClassUniv μ₃ = 2 := by
    dsimp [R, μ₃]; rw [StrictlyLocalCentrality.evalClassUniv_rootedComponentClass,
      degreeStrictlyLocalCentrality_eval, Graph.degree_ofSimpleGraph]
    have hnb : ((⊤ : SimpleGraph (Fin 3)).degree 0 : ℕ) = 2 := by decide
    simp [hnb]
  have hsurv_eq : (μ : Measure RootedMultigraphClass).real {x | R.evalClassUniv x ≤ 1} = 1 / 4 := by
    have h1 : μ₁ ∈ {x : RootedMultigraphClass | R.evalClassUniv x ≤ 1} := by
      rw [Set.mem_ofPred_eq, hdeg₁]; norm_num
    have h3 : μ₃ ∉ {x : RootedMultigraphClass | R.evalClassUniv x ≤ 1} := by
      rw [Set.mem_ofPred_eq, hdeg₃]; norm_num
    dsimp [μ]
    rw [Measure.real_def, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ (R.isClopen_evalClassUniv_le 1).isClosed.measurableSet,
      Measure.dirac_apply' _ (R.isClopen_evalClassUniv_le 1).isClosed.measurableSet]
    simp [Set.indicator, h1, h3]
  have hsurv_pos : 0 < (μ : Measure RootedMultigraphClass).real {x | R.evalClassUniv x ≤ 1} := by
    rw [hsurv_eq]; norm_num
  have hcard_prob : ∀ M : ℕ,
      Tendsto (fun n ↦ (witnessUniformMeasure n).real {ω | Nat.card V(G n ω) < M})
        atTop (𝓝 0) := by
    intro M
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hcard M] with n hn
    have hem : {ω : Fin (n + 2) | Nat.card V(G n ω) < M} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact hn ω
    rw [hem, measureReal_empty]
  exact ⟨fun n ↦ Fin (n + 2), fun _ ↦ inferInstance, witnessUniformMeasure,
    fun _ ↦ inferInstance,
    α, β, G, hloc, μ, fun n ω ↦ ⟨hfin n ω, hne n ω⟩, hcard, hprob, hweak, hsurv_eq, hsurv_pos,
    by rw [hsurv_eq]; norm_num, tendstoLocallyInProb_killedGraph hprob hfin hne R 1 hsurv_pos,
    fun ε hε ↦ tendsto_maxComponentCard_killedGraph_le_one hprob hfin hne hcard_prob R 1 hε,
    tendsto_expected_componentCount_killedGraph_div hweak hfin R 1⟩

/-! ### 2. Sections A.2.2 & A.4 Joint Witnesses (Configuration Model) -/

private noncomputable def witnessPMF1 : PMF ℕ :=
  PMF.ofFinset (fun j : ℕ ↦ ENNReal.ofReal (if j = 1 then 1 / 4 else if j = 3 then 3 / 4 else 0))
    {1, 3}
    (by
      rw [Finset.sum_pair (by decide), ite_eq_left_iff.mpr (by decide),
        ite_eq_right_iff.mpr (by decide : (3 : ℕ) = 1 → _),
        ite_eq_left_iff.mpr (by decide), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num)
    (fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [hj.1, hj.2])

private lemma witnessPMF1_toReal (j : ℕ) :
    (witnessPMF1 j).toReal = if j = 1 then 1 / 4 else if j = 3 then 3 / 4 else 0 := by
  change (PMF.ofFinset _ _ _ _ j).toReal = _
  rw [PMF.ofFinset_apply, ENNReal.toReal_ofReal (by split_ifs <;> norm_num)]

private noncomputable def witnessPMF2 : PMF ℕ :=
  PMF.ofFinset (fun j : ℕ ↦ ENNReal.ofReal (if j = 1 then 1 / 8 else if j = 3 then 7 / 8 else 0))
    {1, 3}
    (by
      rw [Finset.sum_pair (by decide), ite_eq_left_iff.mpr (by decide),
        ite_eq_right_iff.mpr (by decide : (3 : ℕ) = 1 → _),
        ite_eq_left_iff.mpr (by decide), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num)
    (fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [hj.1, hj.2])

private lemma witnessPMF2_toReal (j : ℕ) :
    (witnessPMF2 j).toReal = if j = 1 then 1 / 8 else if j = 3 then 7 / 8 else 0 := by
  change (PMF.ofFinset _ _ _ _ j).toReal = _
  rw [PMF.ofFinset_apply, ENNReal.toReal_ofReal (by split_ifs <;> norm_num)]

private lemma witnessDegSeq_props (a : ℕ) (_ : 1 ≤ a) (ha7 : a ≤ 7)
    (ha_even : Even (8 * 3 - 2 * a)) :
    let d : ∀ n : ℕ, Fin (8 * (n + 1)) → ℕ := fun n v ↦ if v.1 < a * (n + 1) then 1 else 3
    (∀ n, degreeCount (d n) 1 = a * (n + 1)) ∧
    (∀ n, degreeCount (d n) 3 = (8 - a) * (n + 1)) ∧
    (∀ n j, j ≠ 1 → j ≠ 3 → degreeCount (d n) j = 0) ∧
    (∀ n, degreeSequenceSum (d n) = (24 - 2 * a) * (n + 1)) ∧
    (∀ n, Even (degreeSequenceSum (d n))) := by
  dsimp only
  let d : ∀ n : ℕ, Fin (8 * (n + 1)) → ℕ := fun n v ↦ if v.1 < a * (n + 1) then 1 else 3
  have hdc1 : ∀ n, degreeCount (d n) 1 = a * (n + 1) := fun n ↦ by
    rw [degreeCount_def, ← Finset.card_range (a * (n + 1))]
    exact Finset.card_bij (fun (v : Fin (8 * (n + 1))) _ ↦ v.1)
      (fun v hv ↦ by
        simp only [d, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        split_ifs at hv with hlt <;> [exact Finset.mem_range.mpr hlt; omega])
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, by
          have := Finset.mem_range.mp hk
          have hle : a * (n + 1) ≤ 8 * (n + 1) := Nat.mul_le_mul_right _ (by omega)
          omega⟩,
        by simp [d, Finset.mem_range.mp hk], rfl⟩)
  have hsub : ∀ n, Finset.univ.image (d n) ⊆ {1, 3} := fun n j hj ↦ by
    rcases Finset.mem_image.mp hj with ⟨v, _, rfl⟩; dsimp [d]; split_ifs <;> simp
  have hdc3 : ∀ n, degreeCount (d n) 3 = (8 - a) * (n + 1) := fun n ↦ by
    have htot := sum_degreeCount (d n)
    have hs := Finset.sum_subset (f := degreeCount (d n)) (hsub n) fun j _ hj ↦
      degreeCount_eq_zero_of_notMem (d n) hj
    rw [Finset.sum_pair (by decide), htot, Fintype.card_fin, hdc1 n] at hs
    have hmul : a * (n + 1) + (8 - a) * (n + 1) = 8 * (n + 1) := by
      rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
    omega
  have hdc_other : ∀ n j, j ≠ 1 → j ≠ 3 → degreeCount (d n) j = 0 := fun n j hj1 hj3 ↦ by
    refine degreeCount_eq_zero_of_notMem (d n) fun hm ↦ ?_
    rcases Finset.mem_image.mp hm with ⟨v, _, hv⟩
    dsimp [d] at hv; split_ifs at hv <;> omega
  have hdeg_sum : ∀ n, degreeSequenceSum (d n) = (24 - 2 * a) * (n + 1) := fun n ↦ by
    have h1 := sum_mul_degreeCount (d n)
    have hs := Finset.sum_subset (f := fun j ↦ j * degreeCount (d n) j) (hsub n) fun j _ hj ↦ by
      rw [degreeCount_eq_zero_of_notMem (d n) hj, mul_zero]
    rw [Finset.sum_pair (by decide), h1, hdc1 n, hdc3 n] at hs
    have hcalc : 1 * (a * (n + 1)) + 3 * ((8 - a) * (n + 1)) = (24 - 2 * a) * (n + 1) := by
      have : 1 * a + 3 * (8 - a) = 24 - 2 * a := by omega
      calc 1 * (a * (n + 1)) + 3 * ((8 - a) * (n + 1))
          = (1 * a + 3 * (8 - a)) * (n + 1) := by ring
        _ = (24 - 2 * a) * (n + 1) := by rw [this]
    omega
  refine ⟨hdc1, hdc3, hdc_other, hdeg_sum, fun n ↦ ?_⟩
  rw [hdeg_sum n]
  rcases ha_even with ⟨m, hm⟩
  refine ⟨m * (n + 1), ?_⟩
  calc (24 - 2 * a) * (n + 1)
      = (m + m) * (n + 1) := by rw [← hm]
    _ = m * (n + 1) + m * (n + 1) := by ring

/-- **Unconditional non-degenerate joint-hypothesis witness for Sections A.2.2 & A.4** (proved
strictly under standard Lean axioms, zero megatheorems): constructs growing finite vertex sets
$V_n = \mathrm{Fin}(8(n+1))$, regular even-sum degree sequences $d_1, d_2$, non-degenerate
positive-degree laws $p_1 = \frac{1}{4}\delta_1 + \frac{3}{4}\delta_3 \preccurlyeq_{\mathrm{st}}
p_2 = \frac{1}{8}\delta_1 + \frac{7}{8}\delta_3$ ($p_1 \neq p_2$), and distinct supercritical
$(3/8)$-sequences $r' \preccurlyeq_{p_1} r$ simultaneously satisfying every hypothesis of Theorem
A.2, Corollary A.3 (`0 < barAlphaCrit p₁ < underAlphaCrit p₁ < 1`), Theorem A.4, and Theorem A.6. -/
theorem configuration_model_joint_hypothesis_witness :
    ∃ (V : ℕ → Type) (_ : ∀ n, Fintype (V n)) (_ : ∀ n, DecidableEq (V n))
      (d₁ d₂ : ∀ n, V n → ℕ) (p₁ p₂ : PMF ℕ) (α : ℝ) (r r' : ℕ → ℝ),
      DegreeConditions d₁ p₁ ∧
      IsRegularDegreeSeq d₁ p₁ ∧
      IsRegularDegreeSeq d₂ p₂ ∧
      Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop ∧
      (∀ n, Even (degreeSequenceSum (d₁ n)) ∧ Even (degreeSequenceSum (d₂ n))) ∧
      p₁ 0 = 0 ∧ p₂ 0 = 0 ∧ 0 < p₁ 1 ∧ 0 < p₂ 1 ∧
      (∀ k : ℕ, (p₁ k).toReal < 1) ∧
      StochDomPMF p₁ p₂ ∧ p₁ ≠ p₂ ∧
      (1 : ℝ≥0∞) < nuOrigENNReal p₁ ∧
      0 < barAlphaCrit p₁ ∧ barAlphaCrit p₁ < underAlphaCrit p₁ ∧ underAlphaCrit p₁ < 1 ∧
      IsAlphaSeq p₁ α r ∧ IsAlphaSeq p₁ α r' ∧ r ≠ r' ∧
      StochDomAlpha p₁ r' r ∧
      (1 : ℝ≥0∞) < nuENNReal p₁ r ∧ (1 : ℝ≥0∞) < nuENNReal p₁ r' ∧
      0 < giantVertexProp p₁ r ∧ giantVertexProp p₁ r ≤ giantVertexProp p₁ r' ∧
      0 < giantEdgeProp p₁ r ∧ giantEdgeProp p₁ r ≤ giantEdgeProp p₁ r' ∧
      rhoCM p₁ ≤ rhoCM p₂ := by
  let V : ℕ → Type := fun n ↦ Fin (8 * (n + 1))
  let d₁ : ∀ n, V n → ℕ := fun n v ↦ if v.1 < 2 * (n + 1) then 1 else 3
  let d₂ : ∀ n, V n → ℕ := fun n v ↦ if v.1 < 1 * (n + 1) then 1 else 3
  let p₁ := witnessPMF1
  let p₂ := witnessPMF2
  obtain ⟨hdc1_1, hdc1_3, hdc1_o, hsum1, hev1⟩ :=
    witnessDegSeq_props 2 (by decide) (by decide) ⟨10, by decide⟩
  obtain ⟨hdc2_1, hdc2_3, hdc2_o, hsum2, hev2⟩ :=
    witnessDegSeq_props 1 (by decide) (by decide) ⟨11, by decide⟩
  have hp1_0 : p₁ 0 = 0 := by change PMF.ofFinset _ _ _ _ 0 = 0; rw [PMF.ofFinset_apply]; simp
  have hp2_0 : p₂ 0 = 0 := by change PMF.ofFinset _ _ _ _ 0 = 0; rw [PMF.ofFinset_apply]; simp
  have hp1_1 : 0 < p₁ 1 := by
    change 0 < PMF.ofFinset _ _ _ _ 1; rw [PMF.ofFinset_apply]; simp
  have hp2_1 : 0 < p₂ 1 := by
    change 0 < PMF.ofFinset _ _ _ _ 1; rw [PMF.ofFinset_apply]; simp
  have hsum_p1 : ∀ f : ℕ → ℝ, Summable (fun j : ℕ ↦ f j * (p₁ j).toReal) := fun f ↦
    summable_of_ne_finset_zero (s := {1, 3}) fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [p₁, witnessPMF1_toReal, hj.1, hj.2]
  have hsum_p2 : ∀ f : ℕ → ℝ, Summable (fun j : ℕ ↦ f j * (p₂ j).toReal) := fun f ↦
    summable_of_ne_finset_zero (s := {1, 3}) fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [p₂, witnessPMF2_toReal, hj.1, hj.2]
  have htsum_p1 : ∀ f : ℕ → ℝ,
      (∑' j : ℕ, f j * (p₁ j).toReal) = f 1 * (1 / 4) + f 3 * (3 / 4) := fun f ↦ by
    rw [tsum_eq_sum (s := {1, 3}) fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [p₁, witnessPMF1_toReal, hj.1, hj.2], Finset.sum_pair (by decide)]
    simp [p₁, witnessPMF1_toReal]
  have htsum_p2 : ∀ f : ℕ → ℝ,
      (∑' j : ℕ, f j * (p₂ j).toReal) = f 1 * (1 / 8) + f 3 * (7 / 8) := fun f ↦ by
    rw [tsum_eq_sum (s := {1, 3}) fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [p₂, witnessPMF2_toReal, hj.1, hj.2], Finset.sum_pair (by decide)]
    simp [p₂, witnessPMF2_toReal]
  have hm1 : pmfMean p₁ = 5 / 2 := by rw [pmfMean_def, htsum_p1 (fun j ↦ (j : ℝ))]; norm_num
  have hm2 : pmfMean p₂ = 11 / 4 := by rw [pmfMean_def, htsum_p2 (fun j ↦ (j : ℝ))]; norm_num
  have hcard : Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop := by
    simp only [V, Fintype.card_fin]
    exact tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hprop1 : ∀ j, Tendsto (fun n ↦ empiricalDegreeProp (d₁ n) j) atTop (𝓝 (p₁ j).toReal) := by
    intro j
    have heq : ∀ n, empiricalDegreeProp (d₁ n) j = (p₁ j).toReal := fun n ↦ by
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      by_cases hj1 : j = 1
      · subst hj1; rw [empiricalDegreeProp_def, hdc1_1 n, Fintype.card_fin, witnessPMF1_toReal]
        simp; field_simp [hn]; ring
      · by_cases hj3 : j = 3
        · subst hj3; rw [empiricalDegreeProp_def, hdc1_3 n, Fintype.card_fin, witnessPMF1_toReal]
          simp; field_simp [hn]; ring
        · rw [empiricalDegreeProp_def, show degreeCount (d₁ n) j = 0 from hdc1_o n j hj1 hj3]
          simp [p₁, witnessPMF1_toReal, hj1, hj3]
    simp_rw [heq]; exact tendsto_const_nhds
  have hprop2 : ∀ j, Tendsto (fun n ↦ empiricalDegreeProp (d₂ n) j) atTop (𝓝 (p₂ j).toReal) := by
    intro j
    have heq : ∀ n, empiricalDegreeProp (d₂ n) j = (p₂ j).toReal := fun n ↦ by
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      by_cases hj1 : j = 1
      · subst hj1; rw [empiricalDegreeProp_def, hdc2_1 n, Fintype.card_fin, witnessPMF2_toReal]
        simp; field_simp [hn]
      · by_cases hj3 : j = 3
        · subst hj3; rw [empiricalDegreeProp_def, hdc2_3 n, Fintype.card_fin, witnessPMF2_toReal]
          simp; field_simp [hn]
        · rw [empiricalDegreeProp_def, show degreeCount (d₂ n) j = 0 from hdc2_o n j hj1 hj3]
          simp [p₂, witnessPMF2_toReal, hj1, hj3]
    simp_rw [heq]; exact tendsto_const_nhds
  have hc1 : DegreeConditions d₁ p₁ :=
    { p_zero := hp1_0
      summable_mean := hsum_p1 (fun j ↦ (j : ℝ))
      tendsto_prop := fun j _ ↦ hprop1 j
      tendsto_mean := by
        have heq : (fun n ↦ ∑' j : ℕ, (j : ℝ) * empiricalDegreeProp (d₁ n) j) =
            fun _ ↦ (5 / 2 : ℝ) := by
          ext n; rw [tsum_mul_empiricalDegreeProp (d₁ n), hsum1 n, Fintype.card_fin]
          have hn : (n : ℝ) + 1 ≠ 0 := by positivity
          push_cast; field_simp [hn]; ring
        rw [hm1, heq]; exact tendsto_const_nhds }
  have hreg1 : IsRegularDegreeSeq d₁ p₁ := hc1.isRegularDegreeSeq hcard (Eventually.of_forall hev1)
  have hreg2 : IsRegularDegreeSeq d₂ p₂ :=
    { tendsto_card := hcard
      eventually_even := Eventually.of_forall hev2
      summable_mean := hsum_p2 (fun j ↦ (j : ℝ))
      tendsto_prop := by simp_rw [← empiricalDegreeProp_def]; exact hprop2
      tendsto_mean := by
        have heq : ∀ n, (degreeSequenceSum (d₂ n) : ℝ) / (Fintype.card (V n) : ℝ) = 11 / 4 := by
          intro n; rw [hsum2 n, Fintype.card_fin]
          have hn : (n : ℝ) + 1 ≠ 0 := by positivity
          push_cast; field_simp [hn]; ring
        simp_rw [heq, ← pmfMean_def, hm2]; exact tendsto_const_nhds }
  have hnondeg1 : ∀ k : ℕ, (p₁ k).toReal < 1 := fun k ↦ by
    dsimp [p₁]; rw [witnessPMF1_toReal]; split_ifs <;> norm_num
  have hdom_pmf : StochDomPMF p₁ p₂ := (stochDomPMF_iff_range p₁ p₂).mpr fun K ↦ by
    rcases K with _ | _ | _ | _ | K
    · simp
    · simp [p₁, p₂, witnessPMF1_toReal, witnessPMF2_toReal]
    · simp [Finset.sum_range_succ, p₁, p₂, witnessPMF1_toReal, witnessPMF2_toReal]; norm_num
    · simp [Finset.sum_range_succ, p₁, p₂, witnessPMF1_toReal, witnessPMF2_toReal]; norm_num
    · have hsum_ge4 : ∀ (q : PMF ℕ), (∀ j, 4 ≤ j → q j = 0) →
          ∑ i ∈ Finset.range (K + 4), (q i).toReal = 1 := fun q hq ↦ by
        rw [← tsum_pmf_toReal q, tsum_eq_sum (s := Finset.range (K + 4)) fun j hj ↦ by
          rw [hq j (by have := not_lt.mp (Finset.mem_range.not.mp hj); omega), ENNReal.toReal_zero]]
      rw [hsum_ge4 p₂ (fun j hj ↦ by
            change PMF.ofFinset _ _ _ _ j = 0; rw [PMF.ofFinset_apply]; simp [show j ≠ 1 by omega,
              show j ≠ 3 by omega]),
          hsum_ge4 p₁ (fun j hj ↦ by
            change PMF.ofFinset _ _ _ _ j = 0; rw [PMF.ofFinset_apply]; simp [show j ≠ 1 by omega,
              show j ≠ 3 by omega])]
  have hp_ne : p₁ ≠ p₂ := fun heq ↦ by
    have h := congrArg (fun q : PMF ℕ ↦ (q 1).toReal) heq
    simp [p₁, p₂, witnessPMF1_toReal, witnessPMF2_toReal] at h
  have hnu_orig1 : (1 : ℝ≥0∞) < nuOrigENNReal p₁ := by
    rw [nuOrigENNReal_def, one_lt_nuENNReal_iff hp1_0 hc1.summable_mean isRemovalSeq_zero
      (summable_nu_term_of_secondMoment isRemovalSeq_zero (hsum_p1 (fun j ↦ (j : ℝ) ^ 2))),
      nuReal_def, hm1, htsum_p1 (fun j ↦ (j : ℝ) * ((j : ℝ) - 1) * (1 - 0))]
    norm_num
  let r : ℕ → ℝ := fun j ↦ if j = 1 then 1 / 2 else if j = 3 then 1 / 3 else 0
  have hr_rem : IsRemovalSeq r := by
    rw [isRemovalSeq_iff]; intro j _; dsimp [r]; split_ifs <;> constructor <;> norm_num
  have hr_alpha : IsAlphaSeq p₁ (3 / 8) r := by
    refine isAlphaSeq_iff.mpr ⟨by constructor <;> norm_num, hr_rem, ?_⟩
    rw [expectedRemoval_def]; simp_rw [mul_comm (p₁ _).toReal]
    rw [htsum_p1 r]; dsimp [r]; norm_num
  have hnu_r : (1 : ℝ≥0∞) < nuENNReal p₁ r := by
    rw [one_lt_nuENNReal_iff hp1_0 hc1.summable_mean hr_rem
      (summable_nu_term_of_secondMoment hr_rem (hsum_p1 (fun j ↦ (j : ℝ) ^ 2))),
      nuReal_def, hm1, htsum_p1 (fun j ↦ (j : ℝ) * ((j : ℝ) - 1) * (1 - r j))]
    dsimp [r]; norm_num
  have heps_mem : (1 / 16 : ℝ) ∈ Set.Icc 0 (epsMax p₁ r 1 2) := by
    rw [epsMax_def]; simp [p₁, witnessPMF1_toReal, r]; constructor <;> norm_num
  let r' := epsTransform p₁ r 1 2 (1 / 16)
  have hr'_alpha : IsAlphaSeq p₁ (3 / 8) r' :=
    isAlphaSeq_epsTransform hr_alpha le_rfl (by decide) heps_mem
  have hr_ne : r ≠ r' := fun heq ↦ by
    have h := congrFun heq 1
    dsimp [r', r] at h; rw [epsTransform_apply_first] at h
    simp [p₁, witnessPMF1_toReal] at h
  have hdom_r : StochDomAlpha p₁ r' r := by
    rw [stochDomAlpha_iff_range hp1_0 hr'_alpha hr_alpha]; intro K
    rcases K with _ | _ | _ | _ | K
    · simp
    · simp [hp1_0]
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hp1_0,
        ENNReal.toReal_zero, zero_mul]
      dsimp only [r']
      rw [pmf_mul_epsTransform_first heps_mem]
      simp [p₁, witnessPMF1_toReal, r]
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hp1_0,
        ENNReal.toReal_zero, zero_mul]
      dsimp only [r']
      rw [pmf_mul_epsTransform_first heps_mem,
        epsTransform_apply_of_ne p₁ r (by decide : 2 ≠ 1) (by decide : 2 ≠ 1 + 2)]
      simp [p₁, witnessPMF1_toReal, r]
    · have htail_eq : ∀ s : ℕ → ℝ, IsAlphaSeq p₁ (3 / 8) s →
          ∑ i ∈ Finset.range (K + 4), (p₁ i).toReal * s i = 3 / 8 := fun s hs ↦ by
        rw [← hs.expectedRemoval_eq, expectedRemoval_def,
          tsum_eq_sum (s := Finset.range (K + 4)) fun j hj ↦ by
            have hj4 : 4 ≤ j := by have := not_lt.mp (Finset.mem_range.not.mp hj); omega
            simp [p₁, witnessPMF1_toReal, show j ≠ 1 by omega, show j ≠ 3 by omega]]
      rw [htail_eq r hr_alpha, htail_eq r' hr'_alpha]
  have hnu_r' : (1 : ℝ≥0∞) < nuENNReal p₁ r' :=
    one_lt_nuENNReal_epsTransform hp1_0 hc1.summable_mean hr_rem hnu_r le_rfl (by decide) heps_mem
  have hcomp := stochastic_comparison_alphaSeq hp1_0 hc1.summable_mean hr_alpha hr'_alpha hdom_r
  exact ⟨V, inferInstance, inferInstance, d₁, d₂, p₁, p₂, 3 / 8, r, r', hc1, hreg1, hreg2, hcard,
    fun n ↦ ⟨hev1 n, hev2 n⟩, hp1_0, hp2_0, hp1_1, hp2_1, hnondeg1, hdom_pmf, hp_ne, hnu_orig1,
    barAlphaCrit_pos hp1_0 hc1.summable_mean hnu_orig1,
    barAlphaCrit_lt_underAlphaCrit hp1_0 hc1.summable_mean hnu_orig1 hnondeg1,
    underAlphaCrit_lt_one_of_summable_sq hp1_0 hc1.summable_mean (hsum_p1 (fun j ↦ (j : ℝ) ^ 2)),
    hr_alpha, hr'_alpha, hr_ne, hdom_r, hnu_r, hnu_r',
    (hr_alpha.giantVertexProp_pos_iff hp1_0 hc1.summable_mean).mpr hnu_r, hcomp.1.2.1,
    (hr_alpha.giantEdgeProp_pos_iff hp1_0 hc1.summable_mean).mpr hnu_r, hcomp.2.1.2.1,
    rhoCM_le_of_stochDomPMF hp1_0 hp2_0 hreg2.summable_mean hdom_pmf⟩

/-- **Combined configuration-model giant-component asymptotics witness**: instantiates Theorem A.2,
Corollary A.3 (on empirical degree-quantile removal), and Theorem A.6 simultaneously on the
non-degenerate sequence from `configuration_model_joint_hypothesis_witness`. -/
theorem configuration_model_joint_asymptotics_witness :
    ∃ (V : ℕ → Type) (_ : ∀ n, Fintype (V n)) (_ : ∀ n, DecidableEq (V n))
      (d₁ d₂ : ∀ n, V n → ℕ) (p₁ p₂ : PMF ℕ) (α α_sub : ℝ) (r : ℕ → ℝ),
      DegreeConditions d₁ p₁ ∧
      IsAlphaSeq p₁ α r ∧
      StochDomPMF p₁ p₂ ∧ p₁ ≠ p₂ ∧
      0 < barAlphaCrit p₁ ∧ barAlphaCrit p₁ < underAlphaCrit p₁ ∧
      TendstoUnifDegRemoval d₁ (fun _ ↦ r)
        (fun n C S ↦ (maxComponentVertices C S : ℝ) / (Fintype.card (V n) : ℝ))
        (giantVertexProp p₁ r) ∧
      0 < giantVertexProp p₁ r ∧
      TendstoUnifDegRemoval d₁ (fun _ ↦ r)
        (fun n C S ↦ (maxComponentEdges C S : ℝ) / (Fintype.card (V n) : ℝ))
        (giantEdgeProp p₁ r) ∧
      0 < giantEdgeProp p₁ r ∧
      TendstoUnifDegRemoval d₁ (fun n ↦ empiricalTopRemovalSeq (d₁ n) α_sub)
        (fun n C S ↦ (maxComponentVertices C S : ℝ) / (Fintype.card (V n) : ℝ)) 0 ∧
      TendstoUnifDegRemoval d₁ (fun n ↦ empiricalBottomRemovalSeq (d₁ n) α_sub)
        (fun n C S ↦ (maxComponentVertices C S : ℝ) / (Fintype.card (V n) : ℝ))
        (giantVertexProp p₁ (bottomRemovalSeq p₁ α_sub)) ∧
      0 < giantVertexProp p₁ (bottomRemovalSeq p₁ α_sub) ∧
      TendstoInConfigProb d₁
        (fun n C ↦ (C.largestComponentVertices : ℝ) / (Fintype.card (V n) : ℝ)) (rhoCM p₁) ∧
      TendstoInConfigProb d₂
        (fun n C ↦ (C.largestComponentVertices : ℝ) / (Fintype.card (V n) : ℝ)) (rhoCM p₂) ∧
      rhoCM p₁ ≤ rhoCM p₂ := by
  obtain ⟨V, _, _, d₁, d₂, p₁, p₂, α, r, _, hc1, hreg1, hreg2, hcard, hev, hp1_0, hp2_0,
    hp1_1, hp2_1, _, hdom_pmf, hp_ne, _, hbar_pos, hbar_lt_under, hunder_lt1, hr_alpha, _, _, _,
    hnu_r, _, _, _, _, _, _⟩ := configuration_model_joint_hypothesis_witness
  have hev1 : ∀ᶠ n in atTop, Even (degreeSequenceSum (d₁ n)) :=
    Eventually.of_forall fun n ↦ (hev n).1
  have hr_const : (fun _ : ℕ ↦ r) ∈ rSetWeak p₁ r :=
    rSet_subset_rSetWeak p₁ r (mem_rSet_iff.mpr ⟨fun _ ↦ hr_alpha.isRemovalSeq,
      fun _ _ ↦ tendsto_const_nhds⟩)
  obtain ⟨hv_r, hv_pos⟩ := giant_vertices_after_removal_supercritical hc1 hcard hev1 hr_alpha
    hr_const hnu_r
  obtain ⟨he_r, he_pos⟩ := giant_edges_after_removal_supercritical hc1 hcard hev1 hr_alpha
    hr_const hnu_r
  let α_sub := (barAlphaCrit p₁ + underAlphaCrit p₁) / 2
  have hα_sub : α_sub ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [α_sub]; linarith, by dsimp [α_sub]; linarith⟩
  have htop_sub := (empirical_top_alpha_removal_giant_subcritical hc1 hcard hev1 hα_sub
    (by dsimp [α_sub]; linarith)).1
  obtain ⟨hbot_sup, hbot_pos, _, _⟩ := empirical_bottom_alpha_removal_giant_supercritical hc1 hcard
    hev1 hα_sub (by dsimp [α_sub]; linarith)
  obtain ⟨hcm1, hcm2, hrho_le⟩ :=
    stochastic_ordering_configuration_model hreg1 hreg2 hp1_0 hp2_0 hp1_1 hp2_1 hdom_pmf
  exact ⟨V, inferInstance, inferInstance, d₁, d₂, p₁, p₂, α, α_sub, r, hc1, hr_alpha, hdom_pmf,
    hp_ne, hbar_pos, hbar_lt_under, hv_r, hv_pos, he_r, he_pos, htop_sub, hbot_sup, hbot_pos,
    hcm1, hcm2, hrho_le⟩

end Papers.arxiv_2303_16596

end
