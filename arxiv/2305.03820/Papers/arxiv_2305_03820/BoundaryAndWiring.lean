module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Hanks, Baike She, Matthew Hale, Evan
   Patterson, Matthew Klawonn, James Fairbanks, "Modeling Model Predictive Control: A Category
   Theoretic Framework for Multistage Control Problems", arXiv:2305.03820,
   https://arxiv.org/abs/2305.03820v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03820.MpcInParaConv

/-!
# Boundary Conditions, Cross-Timestep Constraints, and Hierarchical Wiring in `Para(Conv)`

This module formalizes Sections 5.1–5.3 of Hanks et al. (`arXiv:2305.03820v1`), encoding initial
and terminal boundary conditions (`totalMpcParaHom`), cross-timestep couplings via copy/merge
(`paraDuplicate`, `paraMerge`, `paraCrossCouple`, `crossTimestepMpcParaHom`), and hierarchical
single-stage composition (`hierarchicalOneStepConvHom`) in $\mathbf{Conv}$ and
$\mathrm{Para}(\mathbf{Conv})$. All results are proved under standard Lean axioms.

## Main declarations

- Section 5.1: `terminalCostConvHom`, `terminalCostParaHom`, `terminalRealCostParaHom`,
  `terminalTargetParaHom`, `mpcWithTerminalParaHom`, `mpcWithTerminalParaHom_apply_rollout`,
  `initialStateConvHom`, `initialStateParaHom`, `totalMpcParaHom`, `totalMpcParaHom_param`,
  `totalMpcParaHom_apply_rollout`, `iInf_totalMpcParaHom_zero_terminal_eq_mpcHorizonValue`.
- Section 5.2: `convDuplicate`, `convMerge`, `convDuplicate_comp_convMerge`, `paraDuplicate`,
  `paraMerge`, `paraDuplicate_comp_paraMerge`, `paraCrossCouple`, `paraCrossCouple_apply`,
  `crossTimestepMpcParaHom`, `crossTimestepMpcParaHom_apply_rollout`,
  `crossTimestepMpcParaHom_id_apply_rollout`, `crossTimestepMpcParaHom_id_eq_coe_iff`.
- Section 5.3: `stageStateControlEquiv`, `stageCostConvHom`, `stageConstraintConvHom`,
  `stageDynamicsConvHom`, `hierarchicalOneStepConvHom`, `hierarchicalOneStepConvHom_eq`,
  `paraConvHom_hierarchicalOneStepConvHom`.

## Source correspondence

Anchored to `main.tex`:
- Section 5.1 (`main.tex:1041-1065`, `total_comp.pdf`): terminal/initial boundary morphisms and
  `totalMpcParaHom`.
- Section 5.2 (`main.tex:1067-1101`, `copy_merge.pdf`, `cross_constraint.pdf`): `convDuplicate`,
  `convMerge`, `paraDuplicate`, `paraMerge`, `paraCrossCouple`, and `crossTimestepMpcParaHom`.
- Section 5.3 (`main.tex:1102-1111`, `hierarchical_comp.pdf`): `stageCostConvHom`,
  `stageConstraintConvHom`, `stageDynamicsConvHom`, `hierarchicalOneStepConvHom`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_03820

open CategoryTheory MonoidalCategory Optimization

/-! ### Epigraph convexity and private coordinate/composition helpers -/

/-- Epigraph convexity over `Set.univ` for a real-valued convex function `f : E → ℝ` in `EReal`. -/
theorem convex_epigraph_of_convexOn_univ {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    Convex ℝ {q : E × ℝ | (f q.1 : EReal) ≤ (q.2 : EReal)} := by
  rintro ⟨z₁, t₁⟩ hz₁ ⟨z₂, t₂⟩ hz₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff] at hz₁ hz₂ ⊢
  calc f (a • z₁ + b • z₂) ≤ a * f z₁ + b * f z₂ := by
        simpa [smul_eq_mul] using hf.2 (Set.mem_univ z₁) (Set.mem_univ z₂) ha hb hab
    _ ≤ a * t₁ + b * t₂ :=
        add_le_add (mul_le_mul_of_nonneg_left hz₁ ha) (mul_le_mul_of_nonneg_left hz₂ hb)

/-- Epigraph convexity of `VariationalAnalysis.charIndicator S` for a convex subset `S`. -/
theorem convex_epigraph_charIndicator_set {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) :
    Convex ℝ {q : E × ℝ | VariationalAnalysis.charIndicator S q.1 ≤ (q.2 : EReal)} := by
  have heq : {q : E × ℝ | VariationalAnalysis.charIndicator S q.1 ≤ (q.2 : EReal)} =
      S ×ˢ Set.Ici (0 : ℝ) := by
    ext ⟨z, t⟩; simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ici]
    by_cases hz : z ∈ S
    · rw [VariationalAnalysis.charIndicator_of_mem hz]; simp [hz, ← EReal.coe_zero]
    · rw [VariationalAnalysis.charIndicator_of_notMem hz]; simp [hz]
  rw [heq]; exact hS.prod (convex_Ici 0)

private lemma euclideanCastEquiv_self {m : ℕ} (h : m = m) (x : EuclideanSpace ℝ (Fin m)) :
    euclideanCastEquiv h x = x := by
  rw [Subsingleton.elim h rfl, euclideanCastEquiv_rfl, LinearEquiv.refl_apply]

private lemma cast_zero_add_eq_directSum {P Q G GP : ConvObj} (hPQ : P = Q)
    (hG : G = ConvObj.mk 0) (hGP : GP = G ⊗ P) (hQGP : GP = Q) (q : Q.space) :
    euclideanCastEquiv (congrArg ConvObj.dim hQGP.symm) q =
      euclideanCastEquiv (congrArg ConvObj.dim hGP.symm)
        (euclideanDirectSumEquiv G.dim P.dim
          (euclideanCastEquiv (congrArg ConvObj.dim hG.symm) 0,
            euclideanCastEquiv (congrArg ConvObj.dim hPQ.symm) q)) := by
  cases hPQ; cases hG; cases hGP; simp only [euclideanCastEquiv_rfl, LinearEquiv.refl_apply]; ext k
  have hk : k = Fin.natAdd 0 (Fin.cast (congrArg ConvObj.dim hQGP.symm).symm k) := by ext; simp
  rw [euclideanCastEquiv_apply_ofLp]; conv_rhs => rw [hk, euclideanDirectSumEquiv_apply_natAdd]

private lemma cast_add_zero_eq_directSum {P Q G PG : ConvObj} (hPQ : P = Q)
    (hG : G = ConvObj.mk 0) (hPG : PG = P ⊗ G) (hQPG : PG = Q) (q : Q.space) :
    euclideanCastEquiv (congrArg ConvObj.dim hQPG.symm) q =
      euclideanCastEquiv (congrArg ConvObj.dim hPG.symm)
        (euclideanDirectSumEquiv P.dim G.dim
          (euclideanCastEquiv (congrArg ConvObj.dim hPQ.symm) q,
            euclideanCastEquiv (congrArg ConvObj.dim hG.symm) 0)) := by
  cases hPQ; cases hG; cases hPG; simp only [euclideanCastEquiv_rfl, LinearEquiv.refl_apply]; ext k
  have hk : k = Fin.castAdd 0 (Fin.cast (congrArg ConvObj.dim hQPG.symm).symm k) := by ext; rfl
  conv_rhs => rw [hk, euclideanDirectSumEquiv_apply_castAdd]
  rfl

private lemma paraHom_apply_of_eq_obj {a b : ℕ} {A B : paraConvObj a ⟶ paraConvObj b}
    (hAB : A = B) {Q : ConvObj} (hp : A.param = Q) (q : Q.space)
    (x : EuclideanSpace ℝ (Fin a)) (y : EuclideanSpace ℝ (Fin b)) :
    A.hom (euclideanDirectSumEquiv A.param.dim a
        (euclideanCastEquiv (congrArg ConvObj.dim hp.symm) q, x), y) =
      B.hom (euclideanDirectSumEquiv B.param.dim a
        (euclideanCastEquiv (congrArg ConvObj.dim (hAB ▸ hp).symm) q, x), y) := by
  subst hAB; rfl

private lemma paraHom_apply_of_eq_paraConvHom {a b : ℕ} {H : paraConvObj a ⟶ paraConvObj b}
    {U : ConvObj} {F : (U ⊗ ConvObj.mk a) ⟶ ConvObj.mk b}
    (hH : H = paraConvHom U F) (hp : H.param = U)
    (u : U.space) (x : EuclideanSpace ℝ (Fin a)) (y : EuclideanSpace ℝ (Fin b)) :
    H.hom (euclideanDirectSumEquiv H.param.dim a
        (euclideanCastEquiv (congrArg ConvObj.dim hp.symm) u, x), y) =
      F (euclideanDirectSumEquiv U.dim a (u, x), y) := by
  subst hH
  have h0 : ∀ (P : ConvObj) (hP : P = U)
      (G : (P ⊗ (paraConvObj a).as) ⟶ (paraConvObj b).as)
      (hG : (⟨P, G⟩ : paraConvObj a ⟶ paraConvObj b) = paraConvHom U F),
      G (euclideanDirectSumEquiv P.dim a
        (euclideanCastEquiv (congrArg ConvObj.dim hP.symm) u, x), y) =
        F (euclideanDirectSumEquiv U.dim a (u, x), y) := by
    rintro P rfl G hG; rw [euclideanCastEquiv_rfl, LinearEquiv.refl_apply]
    exact DFunLike.congr_fun (eq_of_heq (Para.Hom.ext_iff.mp hG).2)
      (euclideanDirectSumEquiv P.dim a (u, x), y)
  exact h0 _ hp _ rfl

private lemma paraConv_comp_eval {X Y Z : ParaConv} (f : X ⟶ Y) (g : Y ⟶ Z)
    {p : (f ≫ g).param.space} (u₂ : g.param.space) (u₁ : f.param.space)
    (hp : p = euclideanCastEquiv (congrArg ConvObj.dim (paraConv_comp_param f g).symm)
      (euclideanDirectSumEquiv g.param.dim f.param.dim (u₂, u₁)))
    (x : X.as.space) (z : Z.as.space) (φ ψ : Y.as.space → EReal)
    (hf : ∀ y : Y.as.space, f.hom (euclideanDirectSumEquiv f.param.dim X.as.dim (u₁, x), y) = φ y)
    (hg : ∀ y : Y.as.space, g.hom (euclideanDirectSumEquiv g.param.dim Y.as.dim (u₂, y), z) = ψ y) :
    (f ≫ g).hom (euclideanDirectSumEquiv (f ≫ g).param.dim X.as.dim (p, x), z) =
      ⨅ y : Y.as.space, EReal.upperAdd (φ y) (ψ y) := by
  subst hp; rw [euclideanCastEquiv_rfl]
  refine (paraConv_comp_apply f g u₂ u₁ x z).trans (iInf_congr fun y ↦ ?_); rw [hf y, hg y]

private lemma paraConv_comp_eval_obj {a b c : ℕ}
    (f : paraConvObj a ⟶ paraConvObj b) (g : paraConvObj b ⟶ paraConvObj c)
    {p : (f ≫ g).param.space} (u₂ : g.param.space) (u₁ : f.param.space)
    (hp : p = euclideanCastEquiv (congrArg ConvObj.dim (paraConv_comp_param f g).symm)
      (euclideanDirectSumEquiv g.param.dim f.param.dim (u₂, u₁)))
    (x : EuclideanSpace ℝ (Fin a)) (z : EuclideanSpace ℝ (Fin c))
    (φ ψ : EuclideanSpace ℝ (Fin b) → EReal)
    (hf : ∀ y, f.hom (euclideanDirectSumEquiv f.param.dim a (u₁, x), y) = φ y)
    (hg : ∀ y, g.hom (euclideanDirectSumEquiv g.param.dim b (u₂, y), z) = ψ y) :
    (f ≫ g).hom (euclideanDirectSumEquiv (f ≫ g).param.dim a (p, x), z) =
      ⨅ y : EuclideanSpace ℝ (Fin b), EReal.upperAdd (φ y) (ψ y) :=
  paraConv_comp_eval f g u₂ u₁ hp x z φ ψ hf hg

private lemma crossCouple_param_cast {P₀ W_p P D R : ConvObj}
    (hWH : W_p = P₀) (hD : D = ConvObj.mk 0)
    (hP : P = ConvObj.mk 0 ⊗ W_p) (hR : R = P ⊗ D) (hRH : R = P₀) (p : P₀.space) :
    euclideanCastEquiv (congrArg ConvObj.dim hRH.symm) p =
      euclideanCastEquiv (congrArg ConvObj.dim hR.symm)
        (euclideanDirectSumEquiv P.dim D.dim
          (euclideanCastEquiv (congrArg ConvObj.dim hP.symm)
            (euclideanDirectSumEquiv 0 W_p.dim
              (0, euclideanCastEquiv (congrArg ConvObj.dim hWH.symm) p)),
            euclideanCastEquiv (congrArg ConvObj.dim hD.symm) 0)) := by
  cases hWH; cases hD; cases hP; cases hR
  simp only [euclideanCastEquiv_rfl, LinearEquiv.refl_apply]; ext k
  have hk : k = Fin.castAdd 0 (Fin.natAdd 0 (Fin.cast (congrArg ConvObj.dim hRH.symm).symm k)) := by
    ext; simp [conv_tensorObj_dim]
  rw [euclideanCastEquiv_apply_ofLp]
  conv_rhs => rw [hk, euclideanDirectSumEquiv_apply_castAdd, euclideanDirectSumEquiv_apply_natAdd]

private lemma crossTimestep_param_cast {m : ℕ} {S_p M_p I_p C_p P₁ CS_p All_p P₂ : ConvObj}
    (hS : S_p = ConvObj.mk m) (hM : M_p = I_p) (hC : C_p = M_p)
    (hP₁ : P₁ = ConvObj.mk m ⊗ I_p) (hCS : CS_p = S_p ⊗ C_p) (hAll : All_p = CS_p ⊗ S_p)
    (hAll2 : All_p = P₂) (h1 : P₂.dim = P₁.dim + m)
    (q : P₂.space) (u_last u_zero : EuclideanSpace ℝ (Fin m)) (q_mid : I_p.space)
    (hq : euclideanCastEquiv h1 q =
      euclideanDirectSumEquiv P₁.dim m
        (euclideanCastEquiv (congrArg ConvObj.dim hP₁.symm)
          (euclideanDirectSumEquiv m I_p.dim (u_last, q_mid)), u_zero)) :
    euclideanCastEquiv (congrArg ConvObj.dim hAll2.symm) q =
      euclideanCastEquiv (congrArg ConvObj.dim hAll.symm)
        (euclideanDirectSumEquiv CS_p.dim S_p.dim
          (euclideanCastEquiv (congrArg ConvObj.dim hCS.symm)
            (euclideanDirectSumEquiv S_p.dim C_p.dim
              (euclideanCastEquiv (congrArg ConvObj.dim hS.symm) u_last,
                euclideanCastEquiv (congrArg ConvObj.dim hC.symm)
                  (euclideanCastEquiv (congrArg ConvObj.dim hM.symm) q_mid))),
            euclideanCastEquiv (congrArg ConvObj.dim hS.symm) u_zero)) := by
  cases hS; cases hM; cases hC; cases hP₁; cases hCS; cases hAll
  simp only [euclideanCastEquiv_rfl, LinearEquiv.refl_apply] at hq ⊢
  rw [Subsingleton.elim (congrArg ConvObj.dim hAll2.symm) h1, hq]

private lemma conv_comp_tensor_apply {U X₁ X₂ Z : ConvObj}
    (F : U ⟶ X₁ ⊗ X₂) (G : (X₁ ⊗ X₂) ⟶ Z) (u : U.space) (z : Z.space) :
    (F ≫ G) (u, z) = ⨅ (x₁ : X₁.space) (x₂ : X₂.space),
      EReal.upperAdd (F (u, euclideanDirectSumEquiv X₁.dim X₂.dim (x₁, x₂)))
        (G (euclideanDirectSumEquiv X₁.dim X₂.dim (x₁, x₂), z)) := by
  rw [conv_comp_apply, ← (euclideanDirectSumEquiv X₁.dim X₂.dim).toEquiv.iInf_comp
    (g := fun y ↦ EReal.upperAdd (F (u, y)) (G (y, z))), iInf_prod]; rfl

private lemma leftUnitor_hom_apply_directSum (n : ℕ)
    (u₀ : EuclideanSpace ℝ (Fin 0)) (y x' : EuclideanSpace ℝ (Fin n)) :
    (λ_ (ConvObj.mk n)).hom (euclideanDirectSumEquiv 0 n (u₀, y), x') =
      ConvexBifunction.id (EuclideanSpace ℝ (Fin n)) (y, x') := by
  rw [IsStrictMonoidal.leftUnitor_hom_eq, conv_eqToHom_eq_ofLinear,
    ConvexBifunction.ofLinear_apply, ConvexBifunction.id_apply]
  have heq : euclideanCastEquiv (congrArg ConvObj.dim (IsStrictMonoidal.tensorUnit_tensorObj
      (ConvObj.mk n))) (euclideanDirectSumEquiv 0 n (u₀, y)) = y := by
    ext k
    have hcast : Fin.cast (Nat.zero_add n).symm k = Fin.natAdd 0 k := by
      ext; exact (Nat.zero_add k.val).symm
    rw [euclideanCastEquiv_apply_ofLp, hcast, euclideanDirectSumEquiv_apply_natAdd]
  classical
  by_cases hy : y = x'
  · subst hy; simp [heq]
  · have hne1 : x' ≠ euclideanCastEquiv (congrArg ConvObj.dim (IsStrictMonoidal.tensorUnit_tensorObj
        (ConvObj.mk n))) (euclideanDirectSumEquiv 0 n (u₀, y)) := by rw [heq]; exact Ne.symm hy
    simp [hy, hne1]

private lemma directSum_assoc_cast {a b c d : ℕ} (hbc : b = c + d) (hab : a + b = (a + c) + d)
    (x : EuclideanSpace ℝ (Fin a)) (y : EuclideanSpace ℝ (Fin b))
    (z : EuclideanSpace ℝ (Fin c)) (w : EuclideanSpace ℝ (Fin d))
    (hy : euclideanCastEquiv hbc y = euclideanDirectSumEquiv c d (z, w)) :
    euclideanCastEquiv hab (euclideanDirectSumEquiv a b (x, y)) =
      euclideanDirectSumEquiv (a + c) d (euclideanDirectSumEquiv a c (x, z), w) := by
  ext k; obtain ⟨ij | l, rfl⟩ := finSumFinEquiv.surjective k
  · rw [finSumFinEquiv_apply_left, euclideanDirectSumEquiv_apply_castAdd]
    obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective ij
    · rw [finSumFinEquiv_apply_left, euclideanDirectSumEquiv_apply_castAdd]
      have hc : Fin.cast hab.symm (Fin.castAdd d (Fin.castAdd c i)) = Fin.castAdd b i := by ext; rfl
      rw [euclideanCastEquiv_apply_ofLp, hc, euclideanDirectSumEquiv_apply_castAdd]
    · rw [finSumFinEquiv_apply_right, euclideanDirectSumEquiv_apply_natAdd]
      have hc : Fin.cast hab.symm (Fin.castAdd d (Fin.natAdd a j)) =
          Fin.natAdd a (Fin.cast hbc.symm (Fin.castAdd d j)) := by ext; rfl
      rw [euclideanCastEquiv_apply_ofLp, hc, euclideanDirectSumEquiv_apply_natAdd]
      simpa [euclideanCastEquiv_apply_ofLp, euclideanDirectSumEquiv_apply_castAdd] using
        congrArg (fun v ↦ v.ofLp (Fin.castAdd d j)) hy
  · rw [finSumFinEquiv_apply_right, euclideanDirectSumEquiv_apply_natAdd]
    have hc : Fin.cast hab.symm (Fin.natAdd (a + c) l) =
        Fin.natAdd a (Fin.cast hbc.symm (Fin.natAdd c l)) := by ext; exact Nat.add_assoc a c l.val
    rw [euclideanCastEquiv_apply_ofLp, hc, euclideanDirectSumEquiv_apply_natAdd]
    simpa [euclideanCastEquiv_apply_ofLp, euclideanDirectSumEquiv_apply_natAdd] using
      congrArg (fun v ↦ v.ofLp (Fin.natAdd c l)) hy

private lemma iterParamEquiv_split_zero (m : ℕ) :
    ∀ (k : ℕ) (v : Fin (k + 1) → EuclideanSpace ℝ (Fin m))
      (h : (Para.iterParam (ConvObj.mk m) (k + 1)).dim =
        (Para.iterParam (ConvObj.mk m) k).dim + m),
      euclideanCastEquiv h (iterParamEquiv m (k + 1) v) =
        euclideanDirectSumEquiv (Para.iterParam (ConvObj.mk m) k).dim m
          (iterParamEquiv m k (Fin.tail v), v 0)
  | 0, v, h => by
    ext idx
    have hv : v (Fin.last 0) = v 0 := by congr 1
    have h0 : (Para.iterParam (ConvObj.mk m) 0).dim = 0 := by
      rw [Para.iterParam_zero, conv_tensorUnit_dim]
    rw [euclideanCastEquiv_apply_ofLp, iterParamEquiv_succ_apply]
    have hce : (Para.iterParam (ConvObj.mk m) 0).dim + m = m := by rw [h0, Nat.zero_add]
    have hlhs : Fin.cast h.symm idx =
        Fin.castAdd (Para.iterParam (ConvObj.mk m) 0).dim (Fin.cast hce idx) := by ext; rfl
    have hrhs : idx = Fin.natAdd (Para.iterParam (ConvObj.mk m) 0).dim (Fin.cast hce idx) := by
      ext; simp only [Fin.val_natAdd, Fin.val_cast]; omega
    rw [hlhs, euclideanDirectSumEquiv_apply_castAdd]
    conv_rhs => rw [hrhs, euclideanDirectSumEquiv_apply_natAdd]
    rw [hv]
  | k + 1, v, h => by
    have hbc : (Para.iterParam (ConvObj.mk m) (k + 1)).dim =
        (Para.iterParam (ConvObj.mk m) k).dim + m := by
      simp only [Para.iterParam_succ, conv_tensorObj_dim]; omega
    have ih := iterParamEquiv_split_zero m k (Fin.init v) hbc
    have hti : Fin.tail (Fin.init v) = Fin.init (Fin.tail v) := by ext j; rfl
    rw [hti, show (Fin.init v) 0 = v 0 from rfl] at ih
    exact (congrArg (euclideanCastEquiv h) (iterParamEquiv_succ_apply m (k + 1) v)).trans
      ((directSum_assoc_cast hbc h (v (Fin.last (k + 1))) (iterParamEquiv m (k + 1) (Fin.init v))
        (iterParamEquiv m k (Fin.init (Fin.tail v))) (v 0) ih).trans
        (congrArg (fun z ↦ euclideanDirectSumEquiv _ m (z, v 0))
          (iterParamEquiv_succ_apply m k (Fin.tail v)).symm))

private lemma iInf_prop_eq_ite (P : Prop) [Decidable P] (v : EReal) :
    (⨅ (_ : P), v) = if P then v else ⊤ := by by_cases h : P <;> simp [h]

/-! ### Section 5.1: Modeling initial and terminal constraints and costs -/

section BoundaryPrimitives

variable {n : ℕ}

/-- Terminal cost or constraint morphism `(⟨0⟩ ⊗ ⟨n⟩) ⟶ ⟨0⟩` in `ConvObj` induced by an
extended-real function `t : ℝ^n → EReal` with convex epigraph. -/
noncomputable def terminalCostConvHom (t : EuclideanSpace ℝ (Fin n) → EReal)
    (ht : Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ | t q.1 ≤ (q.2 : EReal)}) :
    (ConvObj.mk 0 ⊗ ConvObj.mk n) ⟶ ConvObj.mk 0 := by
  let L : ((ConvObj.mk 0 ⊗ ConvObj.mk n).space × (ConvObj.mk 0).space) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n) :=
    (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin n))).comp
      ((euclideanDirectSumEquiv 0 n).symm.toLinearMap.comp
        (LinearMap.fst ℝ (ConvObj.mk 0 ⊗ ConvObj.mk n).space (ConvObj.mk 0).space))
  exact ⟨fun q ↦ t (L q), ht.linear_preimage (L.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ))⟩

/-- Unapplied function coercion of `terminalCostConvHom`. -/
theorem terminalCostConvHom_def (t : EuclideanSpace ℝ (Fin n) → EReal)
    (ht : Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ | t q.1 ≤ (q.2 : EReal)}) :
    ⇑(terminalCostConvHom t ht) = fun q ↦ t (((euclideanDirectSumEquiv 0 n).symm q.1).2) := by
  unfold terminalCostConvHom; rfl

/-- Pointwise evaluation of `terminalCostConvHom`. -/
@[simp]
theorem terminalCostConvHom_apply (t : EuclideanSpace ℝ (Fin n) → EReal)
    (ht : Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ | t q.1 ≤ (q.2 : EReal)})
    (q : (ConvObj.mk 0 ⊗ ConvObj.mk n).space × (ConvObj.mk 0).space) :
    terminalCostConvHom t ht q = t (((euclideanDirectSumEquiv 0 n).symm q.1).2) :=
  congr_fun (terminalCostConvHom_def t ht) q

/-- Parameterized morphism `(ℝ^0, T) : X ⟶ ℝ^0` in `ParaConv` with control space `⟨0⟩`. -/
noncomputable def terminalCostParaHom (t : EuclideanSpace ℝ (Fin n) → EReal)
    (ht : Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ | t q.1 ≤ (q.2 : EReal)}) :
    paraConvObj n ⟶ paraConvObj 0 := paraConvHom ⟨0⟩ (terminalCostConvHom t ht)

/-- Unapplied definitional unfolding of `terminalCostParaHom`. -/
theorem terminalCostParaHom_def (t : EuclideanSpace ℝ (Fin n) → EReal)
    (ht : Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ | t q.1 ≤ (q.2 : EReal)}) :
    terminalCostParaHom t ht = paraConvHom ⟨0⟩ (terminalCostConvHom t ht) := by
  unfold terminalCostParaHom; rfl

/-- Parameter object of `terminalCostParaHom` is `⟨0⟩`. -/
@[simp]
theorem terminalCostParaHom_param (t : EuclideanSpace ℝ (Fin n) → EReal)
    (ht : Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ | t q.1 ≤ (q.2 : EReal)}) :
    (terminalCostParaHom t ht).param = ⟨0⟩ := by rw [terminalCostParaHom_def, paraConvHom_param]

/-- Pointwise evaluation of `terminalCostParaHom t ht` at state `x` equals `t x`. -/
theorem terminalCostParaHom_apply (t : EuclideanSpace ℝ (Fin n) → EReal)
    (ht : Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ | t q.1 ≤ (q.2 : EReal)})
    (u₀ : EuclideanSpace ℝ (Fin 0)) (x : EuclideanSpace ℝ (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin 0)) :
    (terminalCostParaHom t ht).hom (euclideanDirectSumEquiv (terminalCostParaHom t ht).param.dim n
      (euclideanCastEquiv (congrArg ConvObj.dim (terminalCostParaHom_param t ht).symm) u₀, x),
      y₀) = t x :=
  (paraHom_apply_of_eq_paraConvHom (terminalCostParaHom_def t ht)
    (terminalCostParaHom_param t ht) u₀ x y₀).trans (by simp)

/-- Parameterized terminal-cost morphism `paraConvObj n ⟶ paraConvObj 0` for convex
`t₀ : ℝ^n → ℝ`. -/
noncomputable def terminalRealCostParaHom
    (t₀ : EuclideanSpace ℝ (Fin n) → ℝ) (ht₀ : ConvexOn ℝ Set.univ t₀) :
    paraConvObj n ⟶ paraConvObj 0 :=
  terminalCostParaHom (fun x ↦ (t₀ x : EReal)) (convex_epigraph_of_convexOn_univ ht₀)

/-- Unapplied definitional unfolding of `terminalRealCostParaHom`. -/
theorem terminalRealCostParaHom_def
    (t₀ : EuclideanSpace ℝ (Fin n) → ℝ) (ht₀ : ConvexOn ℝ Set.univ t₀) :
    terminalRealCostParaHom t₀ ht₀ = terminalCostParaHom (fun x ↦ (t₀ x : EReal))
      (convex_epigraph_of_convexOn_univ ht₀) := by unfold terminalRealCostParaHom; rfl

/-- Parameter object of `terminalRealCostParaHom` is `⟨0⟩`. -/
@[simp]
theorem terminalRealCostParaHom_param
    (t₀ : EuclideanSpace ℝ (Fin n) → ℝ) (ht₀ : ConvexOn ℝ Set.univ t₀) :
    (terminalRealCostParaHom t₀ ht₀).param = ⟨0⟩ := by
  rw [terminalRealCostParaHom_def, terminalCostParaHom_param]

/-- Pointwise evaluation of `terminalRealCostParaHom` at state `x` equals `(t₀ x : EReal)`. -/
theorem terminalRealCostParaHom_apply
    (t₀ : EuclideanSpace ℝ (Fin n) → ℝ) (ht₀ : ConvexOn ℝ Set.univ t₀)
    (u₀ : EuclideanSpace ℝ (Fin 0)) (x : EuclideanSpace ℝ (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin 0)) :
    (terminalRealCostParaHom t₀ ht₀).hom
        (euclideanDirectSumEquiv (terminalRealCostParaHom t₀ ht₀).param.dim n
          (euclideanCastEquiv
            (congrArg ConvObj.dim (terminalRealCostParaHom_param t₀ ht₀).symm) u₀, x), y₀) =
      (t₀ x : EReal) :=
  (paraHom_apply_of_eq_obj (terminalRealCostParaHom_def t₀ ht₀)
    (terminalRealCostParaHom_param t₀ ht₀) u₀ x y₀).trans (terminalCostParaHom_apply _ _ u₀ x y₀)

/-- Parameterized terminal-target morphism enforcing `x_N = c` (`0` at `c`, `⊤` elsewhere). -/
noncomputable def terminalTargetParaHom (c : EuclideanSpace ℝ (Fin n)) :
    paraConvObj n ⟶ paraConvObj 0 :=
  terminalCostParaHom (VariationalAnalysis.charIndicator {c})
    (convex_epigraph_charIndicator_set (convex_singleton c))

/-- Unapplied definitional unfolding of `terminalTargetParaHom`. -/
theorem terminalTargetParaHom_def (c : EuclideanSpace ℝ (Fin n)) :
    terminalTargetParaHom c = terminalCostParaHom (VariationalAnalysis.charIndicator {c})
      (convex_epigraph_charIndicator_set (convex_singleton c)) := by
  unfold terminalTargetParaHom; rfl

/-- Parameter object of `terminalTargetParaHom` is `⟨0⟩`. -/
@[simp]
theorem terminalTargetParaHom_param (c : EuclideanSpace ℝ (Fin n)) :
    (terminalTargetParaHom c).param = ⟨0⟩ := by
  rw [terminalTargetParaHom_def, terminalCostParaHom_param]

/-- Pointwise evaluation of `terminalTargetParaHom c`: `0` when `x = c` and `⊤` when `x ≠ c`. -/
theorem terminalTargetParaHom_apply (c : EuclideanSpace ℝ (Fin n))
    (u₀ : EuclideanSpace ℝ (Fin 0)) (x : EuclideanSpace ℝ (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin 0)) :
    (terminalTargetParaHom c).hom
        (euclideanDirectSumEquiv (terminalTargetParaHom c).param.dim n
          (euclideanCastEquiv
            (congrArg ConvObj.dim (terminalTargetParaHom_param c).symm) u₀, x), y₀) =
      (by classical exact if x = c then (0 : EReal) else ⊤) := by
  classical
  refine (paraHom_apply_of_eq_obj (terminalTargetParaHom_def c)
    (terminalTargetParaHom_param c) u₀ x y₀).trans ?_
  refine (terminalCostParaHom_apply _ _ u₀ x y₀).trans ?_
  by_cases hx : x = c
  · subst hx; simp [VariationalAnalysis.charIndicator_of_mem]
  · simp [hx, VariationalAnalysis.charIndicator_of_notMem]

/-- Initial-state indicator morphism `(⟨0⟩ ⊗ ⟨0⟩) ⟶ ⟨n⟩` in `ConvObj` (`0` at `x₀`,
else `⊤`). -/
noncomputable def initialStateConvHom (x₀ : EuclideanSpace ℝ (Fin n)) :
    (ConvObj.mk 0 ⊗ ConvObj.mk 0) ⟶ ConvObj.mk n :=
  ConvexBifunction.ofConvexRel
    ((convex_univ : Convex ℝ (Set.univ : Set (ConvObj.mk 0 ⊗ ConvObj.mk 0).space)).prod
      (convex_singleton x₀))

/-- Unapplied definitional unfolding of `initialStateConvHom`. -/
theorem initialStateConvHom_def (x₀ : EuclideanSpace ℝ (Fin n)) :
    initialStateConvHom x₀ = ConvexBifunction.ofConvexRel
      ((convex_univ : Convex ℝ (Set.univ : Set (ConvObj.mk 0 ⊗ ConvObj.mk 0).space)).prod
        (convex_singleton x₀)) := by unfold initialStateConvHom; rfl

/-- Pointwise evaluation of `initialStateConvHom x₀`: `0` when `x = x₀` and `⊤` when `x ≠ x₀`. -/
@[simp]
theorem initialStateConvHom_apply (x₀ : EuclideanSpace ℝ (Fin n))
    (w : (ConvObj.mk 0 ⊗ ConvObj.mk 0).space) (x : EuclideanSpace ℝ (Fin n)) :
    initialStateConvHom x₀ (w, x) = (by classical exact if x = x₀ then (0 : EReal) else ⊤) := by
  classical
  rw [initialStateConvHom_def, ConvexBifunction.ofConvexRel_apply]
  by_cases hx : x = x₀
  · subst hx; simp [VariationalAnalysis.charIndicator_of_mem]
  · simp [hx, VariationalAnalysis.charIndicator_of_notMem]

/-- Parameterized initial-state morphism `(ℝ^0, δ_{x₀}) : ℝ^0 ⟶ X` in `ParaConv`. -/
noncomputable def initialStateParaHom (x₀ : EuclideanSpace ℝ (Fin n)) :
    paraConvObj 0 ⟶ paraConvObj n := paraConvHom ⟨0⟩ (initialStateConvHom x₀)

/-- Unapplied definitional unfolding of `initialStateParaHom`. -/
theorem initialStateParaHom_def (x₀ : EuclideanSpace ℝ (Fin n)) :
    initialStateParaHom x₀ = paraConvHom ⟨0⟩ (initialStateConvHom x₀) := by
  unfold initialStateParaHom; rfl

/-- Parameter object of `initialStateParaHom` is `⟨0⟩`. -/
@[simp]
theorem initialStateParaHom_param (x₀ : EuclideanSpace ℝ (Fin n)) :
    (initialStateParaHom x₀).param = ⟨0⟩ := by rw [initialStateParaHom_def, paraConvHom_param]

/-- Pointwise evaluation of `initialStateParaHom x₀`: `0` when `x = x₀` and `⊤` otherwise. -/
theorem initialStateParaHom_apply (x₀ : EuclideanSpace ℝ (Fin n))
    (u₀ v₀ : EuclideanSpace ℝ (Fin 0)) (x : EuclideanSpace ℝ (Fin n)) :
    (initialStateParaHom x₀).hom (euclideanDirectSumEquiv (initialStateParaHom x₀).param.dim 0
      (euclideanCastEquiv (congrArg ConvObj.dim (initialStateParaHom_param x₀).symm) u₀, v₀),
      x) = (by classical exact if x = x₀ then (0 : EReal) else ⊤) :=
  (paraHom_apply_of_eq_paraConvHom (initialStateParaHom_def x₀)
    (initialStateParaHom_param x₀) u₀ v₀ x).trans (initialStateConvHom_apply x₀ _ x)

/-- Epigraph convexity of the zero extended-real terminal cost `fun _ ↦ (0 : EReal)` on `ℝ^n`. -/
theorem convex_epigraph_zero_terminal (n : ℕ) :
    Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ | (0 : EReal) ≤ (q.2 : EReal)} :=
  convex_epigraph_of_convexOn_univ (convexOn_const (0 : ℝ) convex_univ)

end BoundaryPrimitives

section BoundaryMpc

variable {n m p : ℕ}
  (f_d : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
  (ℓ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
  (hℓ : ConvexOn ℝ Set.univ ℓ)
  (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
  (hg : ConvexOn ℝ Set.univ g)

/-- Post-composition `mpcParaPow N ≫ terminalCostParaHom t ht : paraConvObj n ⟶ paraConvObj 0`. -/
noncomputable def mpcWithTerminalParaHom (N : ℕ) (t : EuclideanSpace ℝ (Fin n) → EReal)
    (ht : Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ | t q.1 ≤ (q.2 : EReal)}) :
    paraConvObj n ⟶ paraConvObj 0 := mpcParaPow f_d ℓ hℓ g hg N ≫ terminalCostParaHom t ht

/-- Unapplied definitional unfolding of `mpcWithTerminalParaHom`. -/
theorem mpcWithTerminalParaHom_def (N : ℕ) (t : EuclideanSpace ℝ (Fin n) → EReal)
    (ht : Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ | t q.1 ≤ (q.2 : EReal)}) :
    mpcWithTerminalParaHom f_d ℓ hℓ g hg N t ht =
      mpcParaPow f_d ℓ hℓ g hg N ≫ terminalCostParaHom t ht := by
  unfold mpcWithTerminalParaHom; rfl

/-- Parameter object of `mpcWithTerminalParaHom` equals `Para.iterParam ⟨m⟩ N`. -/
@[simp]
theorem mpcWithTerminalParaHom_param (N : ℕ) (t : EuclideanSpace ℝ (Fin n) → EReal)
    (ht : Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ | t q.1 ≤ (q.2 : EReal)}) :
    (mpcWithTerminalParaHom f_d ℓ hℓ g hg N t ht).param = Para.iterParam (ConvObj.mk m) N := by
  rw [mpcWithTerminalParaHom_def, paraConv_comp_param, terminalCostParaHom_param, mpcParaPow_param]
  exact conv_tensorUnit_tensorObj (Para.iterParam (ConvObj.mk m) N)

/-- Linear equivalence encoding controls `u : Fin N → ℝ^m` into `mpcWithTerminalParaHom` params. -/
noncomputable def mpcWithTerminalParaHomParamEquiv (N : ℕ) (t : EuclideanSpace ℝ (Fin n) → EReal)
    (ht : Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ | t q.1 ≤ (q.2 : EReal)}) :
    (Fin N → EuclideanSpace ℝ (Fin m)) ≃ₗ[ℝ]
      (mpcWithTerminalParaHom f_d ℓ hℓ g hg N t ht).param.space :=
  (iterParamEquiv m N).trans (euclideanCastEquiv
    (congrArg ConvObj.dim (mpcWithTerminalParaHom_param f_d ℓ hℓ g hg N t ht).symm))

/-- Unapplied definitional unfolding of `mpcWithTerminalParaHomParamEquiv`. -/
theorem mpcWithTerminalParaHomParamEquiv_def (N : ℕ) (t : EuclideanSpace ℝ (Fin n) → EReal)
    (ht : Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ | t q.1 ≤ (q.2 : EReal)}) :
    mpcWithTerminalParaHomParamEquiv f_d ℓ hℓ g hg N t ht = (iterParamEquiv m N).trans
      (euclideanCastEquiv
        (congrArg ConvObj.dim (mpcWithTerminalParaHom_param f_d ℓ hℓ g hg N t ht).symm)) := by
  unfold mpcWithTerminalParaHomParamEquiv; rfl

/-- Exact rollout evaluation of `mpcWithTerminalParaHom`: stagewise feasible rollout objective
upper-added with `t (rolloutState f_d x₀ u (Fin.last N))`. -/
theorem mpcWithTerminalParaHom_apply_rollout (N : ℕ) (t : EuclideanSpace ℝ (Fin n) → EReal)
    (ht : Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ | t q.1 ≤ (q.2 : EReal)})
    (u : Fin N → EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin 0)) :
    (mpcWithTerminalParaHom f_d ℓ hℓ g hg N t ht).hom
        (euclideanDirectSumEquiv (mpcWithTerminalParaHom f_d ℓ hℓ g hg N t ht).param.dim n
          (mpcWithTerminalParaHomParamEquiv f_d ℓ hℓ g hg N t ht u, x₀), y₀) =
      ⨅ (_ : ∀ i : Fin N, g (rolloutState (⇑f_d) x₀ u i.castSucc, u i) ≤ 0),
        EReal.upperAdd (mpcHorizonObjective ℓ N (rolloutState (⇑f_d) x₀ u) u : EReal)
          (t (rolloutState (⇑f_d) x₀ u (Fin.last N))) := by
  rw [mpcWithTerminalParaHomParamEquiv_def, LinearEquiv.trans_apply]
  refine (paraHom_apply_of_eq_obj (mpcWithTerminalParaHom_def f_d ℓ hℓ g hg N t ht)
    (mpcWithTerminalParaHom_param f_d ℓ hℓ g hg N t ht) (iterParamEquiv m N u) x₀ y₀).trans ?_
  have hp := by
    simpa only [← mpcParaPowParamEquiv_apply] using cast_zero_add_eq_directSum
      (mpcParaPow_param f_d ℓ hℓ g hg N) (terminalCostParaHom_param t ht)
      (paraConv_comp_param _ _) (mpcWithTerminalParaHom_def f_d ℓ hℓ g hg N t ht ▸
        mpcWithTerminalParaHom_param f_d ℓ hℓ g hg N t ht) (iterParamEquiv m N u)
  refine (paraConv_comp_eval_obj (mpcParaPow f_d ℓ hℓ g hg N) (terminalCostParaHom t ht)
    (euclideanCastEquiv (congrArg ConvObj.dim (terminalCostParaHom_param t ht).symm) 0)
    (mpcParaPowParamEquiv f_d ℓ hℓ g hg N u) hp x₀ y₀ _ (fun y ↦ t y)
    (fun y ↦ mpcParaPow_apply_rollout f_d ℓ hℓ g hg N u x₀ y)
    (fun y ↦ terminalCostParaHom_apply t ht 0 y y₀)).trans (le_antisymm ?_ ?_)
  · refine le_iInf fun hfeas ↦ (iInf_le _ (rolloutState (⇑f_d) x₀ u (Fin.last N))).trans ?_
    rw [iInf_pos ⟨rfl, hfeas⟩]
  · refine le_iInf fun x_N ↦ ?_
    by_cases h : rolloutState (⇑f_d) x₀ u (Fin.last N) = x_N ∧
        ∀ i : Fin N, g (rolloutState (⇑f_d) x₀ u i.castSucc, u i) ≤ 0
    · rw [iInf_pos h, ← h.1]; exact iInf_le _ h.2
    · rw [iInf_neg h, EReal.top_upperAdd]; exact le_top

/-- Piecewise `if ... then ... else ⊤` rollout evaluation of `mpcWithTerminalParaHom`. -/
theorem mpcWithTerminalParaHom_apply_rollout_ite (N : ℕ) (t : EuclideanSpace ℝ (Fin n) → EReal)
    (ht : Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ | t q.1 ≤ (q.2 : EReal)})
    (u : Fin N → EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin 0)) :
    (mpcWithTerminalParaHom f_d ℓ hℓ g hg N t ht).hom
        (euclideanDirectSumEquiv (mpcWithTerminalParaHom f_d ℓ hℓ g hg N t ht).param.dim n
          (mpcWithTerminalParaHomParamEquiv f_d ℓ hℓ g hg N t ht u, x₀), y₀) =
      (by
        classical
        exact if ∀ i : Fin N, g (rolloutState (⇑f_d) x₀ u i.castSucc, u i) ≤ 0 then
          EReal.upperAdd (mpcHorizonObjective ℓ N (rolloutState (⇑f_d) x₀ u) u : EReal)
            (t (rolloutState (⇑f_d) x₀ u (Fin.last N)))
        else ⊤) := by
  classical
  convert (mpcWithTerminalParaHom_apply_rollout f_d ℓ hℓ g hg N t ht u x₀ y₀).trans
    (iInf_prop_eq_ite _ _)

/-- Closed two-sided boundary composite `initialStateParaHom x₀ ≫ mpcParaPow N ≫
terminalCostParaHom t ht : paraConvObj 0 ⟶ paraConvObj 0` in `ParaConv`. -/
noncomputable def totalMpcParaHom (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n))
    (t : EuclideanSpace ℝ (Fin n) → EReal)
    (ht : Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ | t q.1 ≤ (q.2 : EReal)}) :
    paraConvObj 0 ⟶ paraConvObj 0 :=
  initialStateParaHom x₀ ≫ mpcParaPow f_d ℓ hℓ g hg N ≫ terminalCostParaHom t ht

/-- Unapplied definitional unfolding of `totalMpcParaHom`. -/
theorem totalMpcParaHom_def (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n))
    (t : EuclideanSpace ℝ (Fin n) → EReal)
    (ht : Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ | t q.1 ≤ (q.2 : EReal)}) :
    totalMpcParaHom f_d ℓ hℓ g hg N x₀ t ht =
      initialStateParaHom x₀ ≫ mpcParaPow f_d ℓ hℓ g hg N ≫ terminalCostParaHom t ht := by
  unfold totalMpcParaHom; rfl

/-- Parameter object of `totalMpcParaHom` equals `Para.iterParam ⟨m⟩ N`. -/
@[simp]
theorem totalMpcParaHom_param (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n))
    (t : EuclideanSpace ℝ (Fin n) → EReal)
    (ht : Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ | t q.1 ≤ (q.2 : EReal)}) :
    (totalMpcParaHom f_d ℓ hℓ g hg N x₀ t ht).param = Para.iterParam (ConvObj.mk m) N := by
  rw [totalMpcParaHom_def, ← mpcWithTerminalParaHom_def, paraConv_comp_param,
    initialStateParaHom_param]
  exact (conv_tensorObj_tensorUnit (mpcWithTerminalParaHom f_d ℓ hℓ g hg N t ht).param).trans
    (mpcWithTerminalParaHom_param f_d ℓ hℓ g hg N t ht)

/-- Linear equivalence encoding controls `u : Fin N → ℝ^m` into `totalMpcParaHom` params. -/
noncomputable def totalMpcParaHomParamEquiv (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n))
    (t : EuclideanSpace ℝ (Fin n) → EReal)
    (ht : Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ | t q.1 ≤ (q.2 : EReal)}) :
    (Fin N → EuclideanSpace ℝ (Fin m)) ≃ₗ[ℝ]
      (totalMpcParaHom f_d ℓ hℓ g hg N x₀ t ht).param.space :=
  (iterParamEquiv m N).trans (euclideanCastEquiv
    (congrArg ConvObj.dim (totalMpcParaHom_param f_d ℓ hℓ g hg N x₀ t ht).symm))

/-- Unapplied definitional unfolding of `totalMpcParaHomParamEquiv`. -/
theorem totalMpcParaHomParamEquiv_def (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n))
    (t : EuclideanSpace ℝ (Fin n) → EReal)
    (ht : Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ | t q.1 ≤ (q.2 : EReal)}) :
    totalMpcParaHomParamEquiv f_d ℓ hℓ g hg N x₀ t ht = (iterParamEquiv m N).trans
      (euclideanCastEquiv
        (congrArg ConvObj.dim (totalMpcParaHom_param f_d ℓ hℓ g hg N x₀ t ht).symm)) := by
  unfold totalMpcParaHomParamEquiv; rfl

/-- Exact rollout evaluation of `totalMpcParaHom` along a control sequence `u : Fin N → ℝ^m`. -/
theorem totalMpcParaHom_apply_rollout (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n))
    (t : EuclideanSpace ℝ (Fin n) → EReal)
    (ht : Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ | t q.1 ≤ (q.2 : EReal)})
    (u : Fin N → EuclideanSpace ℝ (Fin m)) (v₀ y₀ : EuclideanSpace ℝ (Fin 0)) :
    (totalMpcParaHom f_d ℓ hℓ g hg N x₀ t ht).hom
        (euclideanDirectSumEquiv (totalMpcParaHom f_d ℓ hℓ g hg N x₀ t ht).param.dim 0
          (totalMpcParaHomParamEquiv f_d ℓ hℓ g hg N x₀ t ht u, v₀), y₀) =
      ⨅ (_ : ∀ i : Fin N, g (rolloutState (⇑f_d) x₀ u i.castSucc, u i) ≤ 0),
        EReal.upperAdd (mpcHorizonObjective ℓ N (rolloutState (⇑f_d) x₀ u) u : EReal)
          (t (rolloutState (⇑f_d) x₀ u (Fin.last N))) := by
  have htot : totalMpcParaHom f_d ℓ hℓ g hg N x₀ t ht =
      initialStateParaHom x₀ ≫ mpcWithTerminalParaHom f_d ℓ hℓ g hg N t ht := by
    rw [totalMpcParaHom_def, mpcWithTerminalParaHom_def]
  rw [totalMpcParaHomParamEquiv_def, LinearEquiv.trans_apply]
  refine (paraHom_apply_of_eq_obj htot (totalMpcParaHom_param f_d ℓ hℓ g hg N x₀ t ht)
    (iterParamEquiv m N u) v₀ y₀).trans ?_
  have hp := by
    simpa only [← LinearEquiv.trans_apply, ← mpcWithTerminalParaHomParamEquiv_def] using
      cast_add_zero_eq_directSum (mpcWithTerminalParaHom_param f_d ℓ hℓ g hg N t ht)
        (initialStateParaHom_param x₀) (paraConv_comp_param _ _)
        (htot ▸ totalMpcParaHom_param f_d ℓ hℓ g hg N x₀ t ht) (iterParamEquiv m N u)
  classical
  refine (paraConv_comp_eval_obj (initialStateParaHom x₀)
    (mpcWithTerminalParaHom f_d ℓ hℓ g hg N t ht)
    (mpcWithTerminalParaHomParamEquiv f_d ℓ hℓ g hg N t ht u)
    (euclideanCastEquiv (congrArg ConvObj.dim (initialStateParaHom_param x₀).symm) 0)
    hp v₀ y₀ (fun y ↦ ⨅ (_ : y = x₀), (0 : EReal)) _ (fun y ↦ by
      rw [iInf_prop_eq_ite]; convert initialStateParaHom_apply x₀ 0 v₀ y)
    (fun y ↦ mpcWithTerminalParaHom_apply_rollout f_d ℓ hℓ g hg N t ht u y y₀)).trans
    (le_antisymm ?_ ?_)
  · refine (iInf_le _ x₀).trans ?_; rw [iInf_pos rfl, EReal.zero_upperAdd]
  · refine le_iInf fun x_init ↦ ?_
    by_cases hx : x_init = x₀
    · subst hx; rw [iInf_pos rfl, EReal.zero_upperAdd]
    · rw [iInf_neg hx, EReal.top_upperAdd]; exact le_top

/-- Piecewise `if ... then ... else ⊤` rollout evaluation of `totalMpcParaHom`. -/
theorem totalMpcParaHom_apply_rollout_ite (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n))
    (t : EuclideanSpace ℝ (Fin n) → EReal)
    (ht : Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ | t q.1 ≤ (q.2 : EReal)})
    (u : Fin N → EuclideanSpace ℝ (Fin m)) (v₀ y₀ : EuclideanSpace ℝ (Fin 0)) :
    (totalMpcParaHom f_d ℓ hℓ g hg N x₀ t ht).hom
        (euclideanDirectSumEquiv (totalMpcParaHom f_d ℓ hℓ g hg N x₀ t ht).param.dim 0
          (totalMpcParaHomParamEquiv f_d ℓ hℓ g hg N x₀ t ht u, v₀), y₀) =
      (by
        classical
        exact if ∀ i : Fin N, g (rolloutState (⇑f_d) x₀ u i.castSucc, u i) ≤ 0 then
          EReal.upperAdd (mpcHorizonObjective ℓ N (rolloutState (⇑f_d) x₀ u) u : EReal)
            (t (rolloutState (⇑f_d) x₀ u (Fin.last N)))
        else ⊤) := by
  classical
  convert (totalMpcParaHom_apply_rollout f_d ℓ hℓ g hg N x₀ t ht u v₀ y₀).trans
    (iInf_prop_eq_ite _ _)

/-- Infimizing `totalMpcParaHom` with zero terminal cost over its parameter space recovers
`mpcHorizonValue`. -/
theorem iInf_totalMpcParaHom_zero_terminal_eq_mpcHorizonValue
    (N : ℕ) (x₀ : EuclideanSpace ℝ (Fin n))
    (ht : Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ | (0 : EReal) ≤ (q.2 : EReal)})
    (v₀ y₀ : EuclideanSpace ℝ (Fin 0)) :
    (⨅ p_param : (totalMpcParaHom f_d ℓ hℓ g hg N x₀ (fun _ ↦ (0 : EReal)) ht).param.space,
      (totalMpcParaHom f_d ℓ hℓ g hg N x₀ (fun _ ↦ (0 : EReal)) ht).hom
        (euclideanDirectSumEquiv
          (totalMpcParaHom f_d ℓ hℓ g hg N x₀ (fun _ ↦ (0 : EReal)) ht).param.dim 0
          (p_param, v₀), y₀)) =
      mpcHorizonValue (⇑f_d) ℓ g N x₀ := by
  let e := totalMpcParaHomParamEquiv f_d ℓ hℓ g hg N x₀ (fun _ ↦ (0 : EReal)) ht
  rw [← e.toEquiv.iInf_comp, mpcHorizonValue_eq_iInf_controls]
  refine iInf_congr fun u ↦ ?_; simp only [LinearEquiv.coe_toEquiv]
  rw [totalMpcParaHom_apply_rollout]; exact iInf_congr fun _ ↦ EReal.upperAdd_zero _

end BoundaryMpc

/-! ### Section 5.2: Modeling constraints across timesteps -/

section CrossTimestep

/-- Copy (duplication) morphism `Δ_X : ⟨n⟩ ⟶ ⟨n⟩ ⊗ ⟨n⟩` in `ConvObj` encoding `x = x₁ = x₂`. -/
noncomputable def convDuplicate (n : ℕ) : ConvObj.mk n ⟶ (ConvObj.mk n ⊗ ConvObj.mk n) :=
  (ConvexBifunction.duplicate (EuclideanSpace ℝ (Fin n))).congr
    (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) (euclideanDirectSumEquiv n n)

/-- Unapplied definitional unfolding of `convDuplicate`. -/
theorem convDuplicate_def (n : ℕ) :
    convDuplicate n = (ConvexBifunction.duplicate (EuclideanSpace ℝ (Fin n))).congr
      (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) (euclideanDirectSumEquiv n n) := by
  unfold convDuplicate; rfl

/-- Pointwise evaluation of `convDuplicate n`: `0` when `x = x₁ ∧ x = x₂` and `⊤` otherwise. -/
@[simp]
theorem convDuplicate_apply (n : ℕ) (x x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    convDuplicate n (x, euclideanDirectSumEquiv n n (x₁, x₂)) =
      (by classical exact if x = x₁ ∧ x = x₂ then (0 : EReal) else ⊤) := by
  rw [convDuplicate_def, ConvexBifunction.congr_apply, LinearEquiv.refl_symm,
    LinearEquiv.refl_apply, LinearEquiv.symm_apply_apply, ConvexBifunction.duplicate_apply]
  split_ifs with h₁ <;> simp_all

/-- Merge morphism `μ_X : ⟨n⟩ ⊗ ⟨n⟩ ⟶ ⟨n⟩` in `ConvObj` encoding `x = x₁ = x₂`. -/
noncomputable def convMerge (n : ℕ) : (ConvObj.mk n ⊗ ConvObj.mk n) ⟶ ConvObj.mk n :=
  (ConvexBifunction.merge (EuclideanSpace ℝ (Fin n))).congr
    (euclideanDirectSumEquiv n n) (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)))

/-- Unapplied definitional unfolding of `convMerge`. -/
theorem convMerge_def (n : ℕ) :
    convMerge n = (ConvexBifunction.merge (EuclideanSpace ℝ (Fin n))).congr
      (euclideanDirectSumEquiv n n) (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) := by
  unfold convMerge; rfl

/-- Pointwise evaluation of `convMerge n`: `0` when `x = x₁ ∧ x = x₂` and `⊤` otherwise. -/
@[simp]
theorem convMerge_apply (n : ℕ) (x₁ x₂ x : EuclideanSpace ℝ (Fin n)) :
    convMerge n (euclideanDirectSumEquiv n n (x₁, x₂), x) =
      (by classical exact if x = x₁ ∧ x = x₂ then (0 : EReal) else ⊤) := by
  rw [convMerge_def, ConvexBifunction.congr_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.refl_symm, LinearEquiv.refl_apply, ConvexBifunction.merge_apply]
  split_ifs with h₁ <;> simp_all

private lemma iInf_convDuplicate_upperAdd (d : ℕ) (z : EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EReal) :
    (⨅ (z₁ : EuclideanSpace ℝ (Fin d)) (z₂ : EuclideanSpace ℝ (Fin d)),
      EReal.upperAdd (convDuplicate d (z, euclideanDirectSumEquiv d d (z₁, z₂))) (φ z₁ z₂)) =
      φ z z := by
  classical
  refine le_antisymm ((iInf_le _ z).trans ((iInf_le _ z).trans (by simp [EReal.zero_upperAdd])))
    (le_iInf fun z₁ ↦ le_iInf fun z₂ ↦ ?_)
  rw [convDuplicate_apply]; split_ifs with hz
  · obtain ⟨rfl, rfl⟩ := hz; simp [EReal.zero_upperAdd]
  · rw [EReal.top_upperAdd]; exact le_top

/-- Duplicating a Euclidean state and merging the two copies yields `𝟙 ⟨n⟩` in `ConvObj`. -/
@[simp]
theorem convDuplicate_comp_convMerge (n : ℕ) :
    convDuplicate n ≫ convMerge n = 𝟙 (ConvObj.mk n) := by
  rw [conv_comp_def, convDuplicate_def, convMerge_def, ConvexBifunction.congr_comp,
    ConvexBifunction.merge_comp_duplicate, ConvexBifunction.congr_refl, ← conv_id_def]

/-- Parameterized duplication morphism in `ParaConv` lifted from `convDuplicate n`. -/
noncomputable def paraDuplicate (n : ℕ) :
    paraConvObj n ⟶ paraTensorObj (paraConvObj n) (paraConvObj n) :=
  (Para.lift ConvObj).map (convDuplicate n)

/-- Unapplied definitional unfolding of `paraDuplicate`. -/
theorem paraDuplicate_def (n : ℕ) :
    paraDuplicate n = (Para.lift ConvObj).map (convDuplicate n) := by unfold paraDuplicate; rfl

/-- Parameter object of `paraDuplicate n` is `⟨0⟩`. -/
@[simp]
theorem paraDuplicate_param (n : ℕ) : (paraDuplicate n).param = ⟨0⟩ := by
  rw [paraDuplicate_def, paraConv_lift_param]

/-- Parameterized merge morphism in `ParaConv` lifted from `convMerge n`. -/
noncomputable def paraMerge (n : ℕ) :
    paraTensorObj (paraConvObj n) (paraConvObj n) ⟶ paraConvObj n :=
  (Para.lift ConvObj).map (convMerge n)

/-- Unapplied definitional unfolding of `paraMerge`. -/
theorem paraMerge_def (n : ℕ) : paraMerge n = (Para.lift ConvObj).map (convMerge n) := by
  unfold paraMerge; rfl

/-- Parameter object of `paraMerge n` is `⟨0⟩`. -/
@[simp]
theorem paraMerge_param (n : ℕ) : (paraMerge n).param = ⟨0⟩ := by
  rw [paraMerge_def, paraConv_lift_param]

/-- Sequential composition `paraDuplicate n ≫ paraMerge n` equals `𝟙 (paraConvObj n)`. -/
@[simp]
theorem paraDuplicate_comp_paraMerge (n : ℕ) :
    paraDuplicate n ≫ paraMerge n = 𝟙 (paraConvObj n) := by
  rw [paraDuplicate_def, paraMerge_def]
  change (Para.lift ConvObj).map (convDuplicate n) ≫ (Para.lift ConvObj).map (convMerge n) =
    𝟙 ((Para.lift ConvObj).obj (ConvObj.mk n))
  rw [← (Para.lift ConvObj).map_comp, convDuplicate_comp_convMerge,
    (Para.lift ConvObj).map_id (ConvObj.mk n)]

/-- Cross-stage state-coupling block `paraDuplicate n ≫ paraWhiskerRightHom H F ≫ paraMerge n` in
`ParaConv`. -/
noncomputable def paraCrossCouple {n : ℕ}
    (H : paraConvObj n ⟶ paraConvObj n) (F : ConvObj.mk n ⟶ ConvObj.mk n) :
    paraConvObj n ⟶ paraConvObj n :=
  paraDuplicate n ≫ paraWhiskerRightHom H F ≫ paraMerge n

/-- Unapplied definitional unfolding of `paraCrossCouple`. -/
theorem paraCrossCouple_def {n : ℕ}
    (H : paraConvObj n ⟶ paraConvObj n) (F : ConvObj.mk n ⟶ ConvObj.mk n) :
    paraCrossCouple H F = paraDuplicate n ≫ paraWhiskerRightHom H F ≫ paraMerge n := by
  unfold paraCrossCouple; rfl

/-- Parameter object of `paraCrossCouple H F` equals `H.param`. -/
@[simp]
theorem paraCrossCouple_param {n : ℕ}
    (H : paraConvObj n ⟶ paraConvObj n) (F : ConvObj.mk n ⟶ ConvObj.mk n) :
    (paraCrossCouple H F).param = H.param := by
  let W : paraTensorObj (paraConvObj n) (paraConvObj n) ⟶
      paraTensorObj (paraConvObj n) (paraConvObj n) := paraWhiskerRightHom H F
  have hdef : paraCrossCouple H F = paraDuplicate n ≫ W ≫ paraMerge n := paraCrossCouple_def H F
  rw [hdef, paraConv_comp_param, paraConv_comp_param, paraDuplicate_param, paraMerge_param]
  exact (conv_tensorObj_tensorUnit (ConvObj.mk 0 ⊗ H.param)).trans
    (conv_tensorUnit_tensorObj H.param)

private lemma paraWhiskerRightHom_merge_iInf {n : ℕ}
    (H : paraConvObj n ⟶ paraConvObj n) (F : ConvObj.mk n ⟶ ConvObj.mk n)
    (p : H.param.space) (x_a x_b : EuclideanSpace ℝ (Fin n))
    (w₁₂ : (paraTensorObj (paraConvObj n) (paraConvObj n)).as.space)
    (hw : w₁₂ = euclideanDirectSumEquiv n n (x_a, x_a)) :
    (⨅ z₁₂ : (paraTensorObj (paraConvObj n) (paraConvObj n)).as.space,
      EReal.upperAdd ((paraWhiskerRightHom H F).hom
        (euclideanDirectSumEquiv (paraWhiskerRightHom H F).param.dim
          (paraTensorObj (paraConvObj n) (paraConvObj n)).as.dim
          (euclideanCastEquiv (congrArg ConvObj.dim (paraWhiskerRightHom_param H F).symm) p, w₁₂),
          z₁₂)) (convMerge n (z₁₂, x_b))) =
      EReal.upperAdd (H.hom (euclideanDirectSumEquiv H.param.dim n (p, x_a), x_b))
        (F (x_a, x_b)) := by
  have hpoint : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin n),
      (paraWhiskerRightHom H F).hom (euclideanDirectSumEquiv (paraWhiskerRightHom H F).param.dim
        (paraTensorObj (paraConvObj n) (paraConvObj n)).as.dim
        (euclideanCastEquiv (congrArg ConvObj.dim (paraWhiskerRightHom_param H F).symm) p, w₁₂),
        euclideanDirectSumEquiv n n (z₁, z₂)) =
        EReal.upperAdd (H.hom (euclideanDirectSumEquiv H.param.dim n (p, x_a), z₁))
          (F (x_a, z₂)) := fun z₁ z₂ ↦ by
    have h0 : ∀ (P A : ConvObj) (hP : P = H.param) (hA : A = ConvObj.mk n ⊗ ConvObj.mk n)
        (G : (P ⊗ A) ⟶ A) (hG : HEq G (paraWhiskerRightHom H F).hom) (w : A.space)
        (hw' : w = euclideanCastEquiv (congrArg ConvObj.dim hA.symm)
          (euclideanDirectSumEquiv n n (x_a, x_a)))
        (z : A.space) (hz : z = euclideanCastEquiv (congrArg ConvObj.dim hA.symm)
          (euclideanDirectSumEquiv n n (z₁, z₂))),
        G (euclideanDirectSumEquiv P.dim A.dim
          (euclideanCastEquiv (congrArg ConvObj.dim hP.symm) p, w), z) =
          EReal.upperAdd (H.hom (euclideanDirectSumEquiv H.param.dim n (p, x_a), z₁))
            (F (x_a, z₂)) := by
      intro P A hP hA G hG w hw' z hz
      cases hP; cases hA; cases hw'; cases hz; cases eq_of_heq hG
      simp only [euclideanCastEquiv_rfl, LinearEquiv.refl_apply]
      exact paraWhiskerRightHom_apply H F p x_a x_a z₁ z₂
    exact h0 _ _ (paraWhiskerRightHom_param H F) (paraTensorObj_as _ _)
      (paraWhiskerRightHom H F).hom HEq.rfl w₁₂ (hw.trans (euclideanCastEquiv_self _ _).symm)
      _ (euclideanCastEquiv_self _ _).symm
  let g : (ConvObj.mk n ⊗ ConvObj.mk n).space → EReal := fun z₁₂ ↦ EReal.upperAdd
    ((paraWhiskerRightHom H F).hom (euclideanDirectSumEquiv (paraWhiskerRightHom H F).param.dim
      (paraTensorObj (paraConvObj n) (paraConvObj n)).as.dim
      (euclideanCastEquiv (congrArg ConvObj.dim (paraWhiskerRightHom_param H F).symm) p, w₁₂),
      z₁₂)) (convMerge n (z₁₂, x_b))
  change (⨅ z₁₂ : (ConvObj.mk n ⊗ ConvObj.mk n).space, g z₁₂) = _
  rw [← (euclideanDirectSumEquiv n n).toEquiv.iInf_comp (g := g), iInf_prod]
  dsimp only [LinearEquiv.coe_toEquiv, g]
  refine (iInf_congr fun z₁ ↦ iInf_congr fun z₂ ↦
    congrArg₂ EReal.upperAdd (hpoint z₁ z₂) (convMerge_apply n z₁ z₂ x_b)).trans ?_
  classical
  refine le_antisymm ((iInf_le _ x_b).trans ((iInf_le _ x_b).trans (by simp [EReal.upperAdd_zero])))
    (le_iInf fun z₁ ↦ le_iInf fun z₂ ↦ ?_)
  by_cases hz : x_b = z₁ ∧ x_b = z₂
  · obtain ⟨rfl, rfl⟩ := hz; simp [EReal.upperAdd_zero]
  · simp [hz, EReal.upperAdd_top]

/-- Pointwise evaluation of `paraCrossCouple H F`: upper sum of `H (p, x_a, x_b)` with
`F (x_a, x_b)`. -/
theorem paraCrossCouple_apply {n : ℕ}
    (H : paraConvObj n ⟶ paraConvObj n) (F : ConvObj.mk n ⟶ ConvObj.mk n)
    (p : H.param.space) (x_a x_b : EuclideanSpace ℝ (Fin n)) :
    (paraCrossCouple H F).hom (euclideanDirectSumEquiv (paraCrossCouple H F).param.dim n
      (euclideanCastEquiv (congrArg ConvObj.dim (paraCrossCouple_param H F).symm) p, x_a), x_b) =
      EReal.upperAdd (H.hom (euclideanDirectSumEquiv H.param.dim n (p, x_a), x_b))
        (F (x_a, x_b)) := by
  let W : paraTensorObj (paraConvObj n) (paraConvObj n) ⟶
      paraTensorObj (paraConvObj n) (paraConvObj n) := paraWhiskerRightHom H F
  have hdef : paraCrossCouple H F = paraDuplicate n ≫ W ≫ paraMerge n := paraCrossCouple_def H F
  refine (paraHom_apply_of_eq_obj hdef (paraCrossCouple_param H F) p x_a x_b).trans ?_
  have hp := crossCouple_param_cast (paraWhiskerRightHom_param H F) (paraDuplicate_param n)
    (paraConv_comp_param W (paraMerge n))
    (paraConv_comp_param (paraDuplicate n) (W ≫ paraMerge n))
    (hdef ▸ paraCrossCouple_param H F) p
  have hmerge : ∀ z₁₂ : (paraTensorObj (paraConvObj n) (paraConvObj n)).as.space,
      (paraMerge n).hom (euclideanDirectSumEquiv (paraMerge n).param.dim
        (paraTensorObj (paraConvObj n) (paraConvObj n)).as.dim (0, z₁₂), x_b) =
        convMerge n (z₁₂, x_b) := fun z₁₂ ↦ by
    rw [paraMerge_def]; exact paraConv_lift_apply (convMerge n) 0 z₁₂ x_b
  have hdup : ∀ w₁₂ : (paraTensorObj (paraConvObj n) (paraConvObj n)).as.space,
      (paraDuplicate n).hom (euclideanDirectSumEquiv (paraDuplicate n).param.dim
        (paraConvObj n).as.dim
        (euclideanCastEquiv (congrArg ConvObj.dim (paraDuplicate_param n).symm) 0, x_a), w₁₂) =
        convDuplicate n (x_a, w₁₂) := fun w₁₂ ↦ by
    have h0 : ∀ (P : ConvObj) (hP : P = ⟨0⟩)
        (G : (P ⊗ (paraConvObj n).as) ⟶ (paraTensorObj (paraConvObj n) (paraConvObj n)).as)
        (hG : (⟨P, G⟩ : paraConvObj n ⟶ paraTensorObj (paraConvObj n) (paraConvObj n)) =
          (Para.lift ConvObj).map (convDuplicate n)),
        G (euclideanDirectSumEquiv P.dim (paraConvObj n).as.dim
          (euclideanCastEquiv (congrArg ConvObj.dim hP.symm) 0, x_a), w₁₂) =
          convDuplicate n (x_a, w₁₂) := by
      rintro P rfl G hG; rw [euclideanCastEquiv_rfl, LinearEquiv.refl_apply]
      rw [show G = ((Para.lift ConvObj).map (convDuplicate n)).hom from
        eq_of_heq (Para.Hom.ext_iff.mp hG).2]
      exact paraConv_lift_apply (convDuplicate n) 0 x_a w₁₂
    exact h0 _ (paraDuplicate_param n) _ (paraDuplicate_def n)
  let ψ : (paraTensorObj (paraConvObj n) (paraConvObj n)).as.space → EReal := fun w₁₂ ↦
    ⨅ z₁₂ : (paraTensorObj (paraConvObj n) (paraConvObj n)).as.space, EReal.upperAdd (W.hom
      (euclideanDirectSumEquiv W.param.dim (paraTensorObj (paraConvObj n) (paraConvObj n)).as.dim
        (euclideanCastEquiv (congrArg ConvObj.dim (paraWhiskerRightHom_param H F).symm) p, w₁₂),
        z₁₂)) (convMerge n (z₁₂, x_b))
  have hwm : ∀ w₁₂, (W ≫ paraMerge n).hom (euclideanDirectSumEquiv (W ≫ paraMerge n).param.dim
      (paraTensorObj (paraConvObj n) (paraConvObj n)).as.dim
      (euclideanCastEquiv (congrArg ConvObj.dim (paraConv_comp_param _ _).symm)
        (euclideanDirectSumEquiv (paraMerge n).param.dim W.param.dim
          (0, euclideanCastEquiv (congrArg ConvObj.dim (paraWhiskerRightHom_param H F).symm) p)),
        w₁₂), x_b) = ψ w₁₂ := fun w₁₂ ↦
    paraConv_comp_eval W (paraMerge n) 0 _ rfl w₁₂ x_b _ _ (fun _ ↦ rfl) hmerge
  refine (paraConv_comp_eval (paraDuplicate n) (W ≫ paraMerge n) _ _ hp x_a x_b
    (fun w₁₂ ↦ convDuplicate n (x_a, w₁₂)) ψ hdup hwm).trans ?_
  change (⨅ y : (ConvObj.mk n ⊗ ConvObj.mk n).space,
    EReal.upperAdd (convDuplicate n (x_a, y)) (ψ y)) = _
  rw [← (euclideanDirectSumEquiv n n).toEquiv.iInf_comp
    (g := fun w₁₂ ↦ EReal.upperAdd (convDuplicate n (x_a, w₁₂)) (ψ w₁₂)), iInf_prod]
  simp only [LinearEquiv.coe_toEquiv]; rw [iInf_convDuplicate_upperAdd n x_a]
  exact paraWhiskerRightHom_merge_iInf H F p x_a x_b (euclideanDirectSumEquiv n n (x_a, x_a)) rfl

section CrossTimestepMpc

variable {n m p : ℕ}
  (f_d : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
  (ℓ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
  (hℓ : ConvexOn ℝ Set.univ ℓ)
  (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
  (hg : ConvexOn ℝ Set.univ g)

/-- Multistage MPC morphism over horizon `N = M + 2` in `ParaConv` with a cross-timestep state
coupling `F : ⟨n⟩ ⟶ ⟨n⟩` relating `x₁` and `x_{M+1}`. -/
noncomputable def crossTimestepMpcParaHom (F : ConvObj.mk n ⟶ ConvObj.mk n) (M : ℕ) :
    paraConvObj n ⟶ paraConvObj n :=
  oneStepParaHom f_d ℓ hℓ g hg ≫
    paraCrossCouple (mpcParaPow f_d ℓ hℓ g hg M) F ≫ oneStepParaHom f_d ℓ hℓ g hg

/-- Unapplied definitional unfolding of `crossTimestepMpcParaHom`. -/
theorem crossTimestepMpcParaHom_def (F : ConvObj.mk n ⟶ ConvObj.mk n) (M : ℕ) :
    crossTimestepMpcParaHom f_d ℓ hℓ g hg F M = oneStepParaHom f_d ℓ hℓ g hg ≫
      paraCrossCouple (mpcParaPow f_d ℓ hℓ g hg M) F ≫ oneStepParaHom f_d ℓ hℓ g hg := by
  unfold crossTimestepMpcParaHom; rfl

/-- Parameter object of `crossTimestepMpcParaHom` equals `Para.iterParam ⟨m⟩ (M + 2)`. -/
@[simp]
theorem crossTimestepMpcParaHom_param (F : ConvObj.mk n ⟶ ConvObj.mk n) (M : ℕ) :
    (crossTimestepMpcParaHom f_d ℓ hℓ g hg F M).param = Para.iterParam (ConvObj.mk m) (M + 2) := by
  ext
  simp only [crossTimestepMpcParaHom_def, paraConv_comp_param, oneStepParaHom_param,
    paraCrossCouple_param, mpcParaPow_param, Para.iterParam_succ, conv_tensorObj_dim]
  omega

/-- Linear equivalence encoding horizon-`(M + 2)` controls into `crossTimestepMpcParaHom`. -/
noncomputable def crossTimestepParamEquiv (F : ConvObj.mk n ⟶ ConvObj.mk n) (M : ℕ) :
    (Fin (M + 2) → EuclideanSpace ℝ (Fin m)) ≃ₗ[ℝ]
      (crossTimestepMpcParaHom f_d ℓ hℓ g hg F M).param.space :=
  (iterParamEquiv m (M + 2)).trans (euclideanCastEquiv
    (congrArg ConvObj.dim (crossTimestepMpcParaHom_param f_d ℓ hℓ g hg F M).symm))

/-- Unapplied definitional unfolding of `crossTimestepParamEquiv`. -/
theorem crossTimestepParamEquiv_def (F : ConvObj.mk n ⟶ ConvObj.mk n) (M : ℕ) :
    crossTimestepParamEquiv f_d ℓ hℓ g hg F M = (iterParamEquiv m (M + 2)).trans
      (euclideanCastEquiv
        (congrArg ConvObj.dim (crossTimestepMpcParaHom_param f_d ℓ hℓ g hg F M).symm)) := by
  unfold crossTimestepParamEquiv; rfl

private lemma rolloutState_mid_eq (M : ℕ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : Fin (M + 2) → EuclideanSpace ℝ (Fin m)) (j : Fin (M + 1)) :
    rolloutState (⇑f_d) (rolloutState (⇑f_d) x₀ u ⟨1, by omega⟩) (Fin.init (Fin.tail u)) j =
      rolloutState (⇑f_d) x₀ u j.succ.castSucc := by
  induction j using Fin.induction with
  | zero => rw [rolloutState_zero]; rfl
  | succ i ih =>
    rw [rolloutState_succ, ih]
    have hidx : (i.castSucc.succ : Fin (M + 2)).succ = i.succ.succ.castSucc := by ext; rfl
    have hstep := rolloutState_succ (⇑f_d) x₀ u i.castSucc.succ
    rw [hidx] at hstep; exact hstep.symm

private lemma mpcHorizonObjective_split_two (M : ℕ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : Fin (M + 2) → EuclideanSpace ℝ (Fin m)) :
    mpcHorizonObjective ℓ (M + 2) (rolloutState (⇑f_d) x₀ u) u = ℓ (x₀, u 0) +
      mpcHorizonObjective ℓ M
        (rolloutState (⇑f_d) (rolloutState (⇑f_d) x₀ u ⟨1, by omega⟩) (Fin.init (Fin.tail u)))
        (Fin.init (Fin.tail u)) +
      ℓ (rolloutState (⇑f_d) x₀ u ⟨M + 1, by omega⟩, u (Fin.last (M + 1))) := by
  rw [mpcHorizonObjective_apply, mpcHorizonObjective_apply, Fin.sum_univ_succ,
    Fin.sum_univ_castSucc]
  have h0 : ℓ (rolloutState (⇑f_d) x₀ u (0 : Fin (M + 2)).castSucc, u 0) = ℓ (x₀, u 0) := by
    rw [show (0 : Fin (M + 2)).castSucc = 0 from rfl, rolloutState_zero]
  have hmid :
      ∑ k : Fin M, ℓ (rolloutState (⇑f_d) x₀ u k.castSucc.succ.castSucc, u k.castSucc.succ) =
      ∑ k : Fin M, ℓ (rolloutState (⇑f_d) (rolloutState (⇑f_d) x₀ u ⟨1, by omega⟩)
        (Fin.init (Fin.tail u)) k.castSucc, (Fin.init (Fin.tail u)) k) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [rolloutState_mid_eq f_d M x₀ u k.castSucc]; rfl
  have hlast : ℓ (rolloutState (⇑f_d) x₀ u (Fin.last M).succ.castSucc, u (Fin.last M).succ) =
      ℓ (rolloutState (⇑f_d) x₀ u ⟨M + 1, by omega⟩, u (Fin.last (M + 1))) := by congr 2
  rw [h0, hmid, hlast]; ring

private lemma oneStepParaHom_eval (u_step : EuclideanSpace ℝ (Fin m))
    (x_in x_out : EuclideanSpace ℝ (Fin n)) :
    (oneStepParaHom f_d ℓ hℓ g hg).hom
        (euclideanDirectSumEquiv (oneStepParaHom f_d ℓ hℓ g hg).param.dim n
          (euclideanCastEquiv (congrArg ConvObj.dim (oneStepParaHom_param f_d ℓ hℓ g hg).symm)
            u_step, x_in), x_out) =
      oneStepStageTerm (⇑f_d) ℓ g u_step x_in x_out :=
  (paraHom_apply_of_eq_paraConvHom (oneStepParaHom_def f_d ℓ hℓ g hg)
    (oneStepParaHom_param f_d ℓ hℓ g hg) u_step x_in x_out).trans
    (by rw [oneStepConvHom_apply, oneStepRawBifunction_apply])

/-- Exact rollout evaluation of `crossTimestepMpcParaHom`: `mpcHorizonObjective ℓ (M + 2)`
upper-added with `F (x₁, x_{M+1})`, guarded by terminal matching and stagewise feasibility. -/
theorem crossTimestepMpcParaHom_apply_rollout (F : ConvObj.mk n ⟶ ConvObj.mk n) (M : ℕ)
    (u : Fin (M + 2) → EuclideanSpace ℝ (Fin m)) (x₀ x_N : EuclideanSpace ℝ (Fin n)) :
    (crossTimestepMpcParaHom f_d ℓ hℓ g hg F M).hom
        (euclideanDirectSumEquiv (crossTimestepMpcParaHom f_d ℓ hℓ g hg F M).param.dim n
          (crossTimestepParamEquiv f_d ℓ hℓ g hg F M u, x₀), x_N) =
      ⨅ (_ : rolloutState (⇑f_d) x₀ u (Fin.last (M + 2)) = x_N ∧
          ∀ i : Fin (M + 2), g (rolloutState (⇑f_d) x₀ u i.castSucc, u i) ≤ 0),
        EReal.upperAdd (mpcHorizonObjective ℓ (M + 2) (rolloutState (⇑f_d) x₀ u) u : EReal)
          (F (rolloutState (⇑f_d) x₀ u ⟨1, by omega⟩,
            rolloutState (⇑f_d) x₀ u ⟨M + 1, by omega⟩)) := by
  let r := rolloutState (⇑f_d) x₀ u; let u_mid := Fin.init (Fin.tail u)
  let x₁_star := r ⟨1, by omega⟩; let xM_star := r ⟨M + 1, by omega⟩
  let C := paraCrossCouple (mpcParaPow f_d ℓ hℓ g hg M) F
  let S := oneStepParaHom f_d ℓ hℓ g hg
  have hx₁_eq : x₁_star = f_d (x₀, u 0) := by
    have h := rolloutState_succ (⇑f_d) x₀ u 0
    rw [show (0 : Fin (M + 2)).castSucc = 0 from rfl, rolloutState_zero] at h; exact h
  have hxM_eq : rolloutState (⇑f_d) x₁_star u_mid (Fin.last M) = xM_star :=
    (rolloutState_mid_eq f_d M x₀ u (Fin.last M)).trans (by congr 1)
  have hxN_eq : f_d (xM_star, u (Fin.last (M + 1))) = r (Fin.last (M + 2)) := by
    have h := rolloutState_succ (⇑f_d) x₀ u (Fin.last (M + 1))
    rw [show (Fin.last (M + 1)).castSucc = (⟨M + 1, by omega⟩ : Fin (M + 3)) from rfl,
      show (Fin.last (M + 1)).succ = Fin.last (M + 2) from rfl] at h; exact h.symm
  rw [crossTimestepParamEquiv_def, LinearEquiv.trans_apply]
  refine (paraHom_apply_of_eq_obj (crossTimestepMpcParaHom_def f_d ℓ hℓ g hg F M)
    (crossTimestepMpcParaHom_param f_d ℓ hℓ g hg F M)
    (iterParamEquiv m (M + 2) u) x₀ x_N).trans ?_
  have h1 : (Para.iterParam (ConvObj.mk m) (M + 2)).dim =
      (Para.iterParam (ConvObj.mk m) (M + 1)).dim + m := by
    simp only [Para.iterParam_succ, conv_tensorObj_dim]; omega
  have hsplit : euclideanCastEquiv h1 (iterParamEquiv m (M + 2) u) =
      euclideanDirectSumEquiv (Para.iterParam (ConvObj.mk m) (M + 1)).dim m
        (euclideanCastEquiv (congrArg ConvObj.dim (Para.iterParam_succ (ConvObj.mk m) M).symm)
          (euclideanDirectSumEquiv m (Para.iterParam (ConvObj.mk m) M).dim
            (u (Fin.last (M + 1)), iterParamEquiv m M u_mid)), u 0) := by
    have hsucc := iterParamEquiv_succ_apply m M (Fin.tail u)
    have htl : (Fin.tail u) (Fin.last M) = u (Fin.last (M + 1)) := rfl
    have hti : Fin.init (Fin.tail u) = u_mid := rfl
    rw [htl, hti] at hsucc
    refine (iterParamEquiv_split_zero m (M + 1) u h1).trans ?_; rw [hsucc]
    refine congrArg (fun z ↦ euclideanDirectSumEquiv _ m (z, u 0)) ?_
    change _ = euclideanCastEquiv (rfl : (ConvObj.mk m ⊗ Para.iterParam (ConvObj.mk m) M).dim = _) _
    rw [euclideanCastEquiv_rfl, LinearEquiv.refl_apply]
  have hp := crossTimestep_param_cast (oneStepParaHom_param f_d ℓ hℓ g hg)
    (mpcParaPow_param f_d ℓ hℓ g hg M)
    (paraCrossCouple_param (mpcParaPow f_d ℓ hℓ g hg M) F)
    (Para.iterParam_succ (ConvObj.mk m) M) (paraConv_comp_param C S)
    (paraConv_comp_param S (C ≫ S))
    (crossTimestepMpcParaHom_def f_d ℓ hℓ g hg F M ▸
      crossTimestepMpcParaHom_param f_d ℓ hℓ g hg F M) h1
    (iterParamEquiv m (M + 2) u) (u (Fin.last (M + 1))) (u 0) (iterParamEquiv m M u_mid) hsplit
  let φ_mid : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EReal := fun x₁ x_pen ↦
    EReal.upperAdd (EReal.upperAdd ((mpcParaPow f_d ℓ hℓ g hg M).hom
      (euclideanDirectSumEquiv (mpcParaPow f_d ℓ hℓ g hg M).param.dim n
        (mpcParaPowParamEquiv f_d ℓ hℓ g hg M u_mid, x₁), x_pen)) (F (x₁, x_pen)))
      (oneStepStageTerm (⇑f_d) ℓ g (u (Fin.last (M + 1))) x_pen x_N)
  have hinner : ∀ x₁ : EuclideanSpace ℝ (Fin n),
      (C ≫ S).hom (euclideanDirectSumEquiv (C ≫ S).param.dim n
          (euclideanCastEquiv (congrArg ConvObj.dim (paraConv_comp_param C S).symm)
            (euclideanDirectSumEquiv S.param.dim C.param.dim
              (euclideanCastEquiv (congrArg ConvObj.dim
                (oneStepParaHom_param f_d ℓ hℓ g hg).symm) (u (Fin.last (M + 1))),
                euclideanCastEquiv (congrArg ConvObj.dim
                  (paraCrossCouple_param (mpcParaPow f_d ℓ hℓ g hg M) F).symm)
                  (euclideanCastEquiv (congrArg ConvObj.dim
                    (mpcParaPow_param f_d ℓ hℓ g hg M).symm) (iterParamEquiv m M u_mid)))),
            x₁), x_N) =
      ⨅ x_pen : EuclideanSpace ℝ (Fin n), φ_mid x₁ x_pen := fun x₁ ↦
    paraConv_comp_eval_obj C S _ _ rfl x₁ x_N _ _ (fun x_pen ↦ by
      dsimp only [C]; rw [← mpcParaPowParamEquiv_apply]
      exact paraCrossCouple_apply (mpcParaPow f_d ℓ hℓ g hg M) F
        (mpcParaPowParamEquiv f_d ℓ hℓ g hg M u_mid) x₁ x_pen)
      (fun x_pen ↦ oneStepParaHom_eval f_d ℓ hℓ g hg (u (Fin.last (M + 1))) x_pen x_N)
  refine (paraConv_comp_eval_obj S (C ≫ S) _ _ hp x₀ x_N
    (fun x₁ ↦ oneStepStageTerm (⇑f_d) ℓ g (u 0) x₀ x₁)
    (fun x₁ ↦ ⨅ x_pen : EuclideanSpace ℝ (Fin n), φ_mid x₁ x_pen)
    (fun x₁ ↦ oneStepParaHom_eval f_d ℓ hℓ g hg (u 0) x₀ x₁) hinner).trans ?_
  dsimp only [φ_mid]
  classical
  refine le_antisymm ?_ ?_
  · refine le_iInf fun ⟨hlast, hfeas⟩ ↦ (iInf_le _ x₁_star).trans ?_
    rw [EReal.upperAdd_iInf]; refine (iInf_le _ xM_star).trans ?_
    have hg0 : g (x₀, u 0) ≤ 0 := by
      have hf0 := hfeas 0
      rw [show (0 : Fin (M + 2)).castSucc = 0 from rfl, rolloutState_zero] at hf0; exact hf0
    have hg_mid : ∀ k : Fin M, g (rolloutState (⇑f_d) x₁_star u_mid k.castSucc, u_mid k) ≤ 0 :=
      fun k ↦ by rw [rolloutState_mid_eq f_d M x₀ u k.castSucc]; exact hfeas k.castSucc.succ
    have hs0' : oneStepStageTerm (⇑f_d) ℓ g (u 0) x₀ x₁_star = (ℓ (x₀, u 0) : EReal) := by
      rw [oneStepStageTerm_eq_ite]; exact ite_eq_left_iff.mpr fun hc ↦ absurd ⟨hx₁_eq, hg0⟩ hc
    have hsmid : (mpcParaPow f_d ℓ hℓ g hg M).hom
        (euclideanDirectSumEquiv (mpcParaPow f_d ℓ hℓ g hg M).param.dim n
          (mpcParaPowParamEquiv f_d ℓ hℓ g hg M u_mid, x₁_star), xM_star) =
        (mpcHorizonObjective ℓ M (rolloutState (⇑f_d) x₁_star u_mid) u_mid : EReal) := by
      rw [mpcParaPow_apply_rollout_ite]
      exact ite_eq_left_iff.mpr fun hc ↦ absurd ⟨hxM_eq, hg_mid⟩ hc
    have hslast : oneStepStageTerm (⇑f_d) ℓ g (u (Fin.last (M + 1))) xM_star x_N =
        (ℓ (xM_star, u (Fin.last (M + 1))) : EReal) := by
      rw [oneStepStageTerm_eq_ite]
      exact ite_eq_left_iff.mpr fun hc ↦
        absurd ⟨hlast.symm.trans hxN_eq.symm, hfeas (Fin.last (M + 1))⟩ hc
    rw [hs0', hsmid, hslast, EReal.upperAdd_right_comm _ (F (x₁_star, xM_star)) _,
      ← EReal.upperAdd_assoc (ℓ (x₀, u 0) : EReal), EReal.coe_upperAdd_coe,
      EReal.coe_upperAdd_coe, ← add_assoc, ← mpcHorizonObjective_split_two f_d ℓ M x₀ u]
  · refine le_iInf fun x₁ ↦ ?_; rw [EReal.upperAdd_iInf]; refine le_iInf fun x_pen ↦ ?_
    rw [oneStepStageTerm_eq_ite (⇑f_d) ℓ g (u 0) x₀ x₁]
    by_cases h0 : x₁ = f_d (x₀, u 0) ∧ g (x₀, u 0) ≤ 0
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h0 hc]
      have hx₁ : x₁ = x₁_star := h0.1.trans hx₁_eq.symm
      subst hx₁; rw [mpcParaPow_apply_rollout_ite]
      by_cases hmid : rolloutState (⇑f_d) x₁_star u_mid (Fin.last M) = x_pen ∧
          ∀ k : Fin M, g (rolloutState (⇑f_d) x₁_star u_mid k.castSucc, u_mid k) ≤ 0
      · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hmid hc]
        have hxpen : x_pen = xM_star := hmid.1.symm.trans hxM_eq
        subst hxpen; rw [oneStepStageTerm_eq_ite (⇑f_d) ℓ g (u (Fin.last (M + 1))) xM_star x_N]
        by_cases hlast : x_N = f_d (xM_star, u (Fin.last (M + 1))) ∧
            g (xM_star, u (Fin.last (M + 1))) ≤ 0
        · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hlast hc,
            EReal.upperAdd_right_comm _ (F (x₁_star, xM_star)) _,
            ← EReal.upperAdd_assoc (ℓ (x₀, u 0) : EReal), EReal.coe_upperAdd_coe,
            EReal.coe_upperAdd_coe, ← add_assoc, ← mpcHorizonObjective_split_two f_d ℓ M x₀ u]
          refine iInf_le _ ⟨hxN_eq.symm.trans hlast.1.symm, Fin.cases ?_ (Fin.lastCases hlast.2
            fun k ↦ by have hm := hmid.2 k; rwa [rolloutState_mid_eq f_d M x₀ u k.castSucc] at hm)⟩
          rw [show (0 : Fin (M + 2)).castSucc = 0 from rfl, rolloutState_zero]; exact h0.2
        · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hlast, EReal.upperAdd_top,
            EReal.upperAdd_top]; exact le_top
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hmid, EReal.top_upperAdd,
          EReal.top_upperAdd, EReal.upperAdd_top]; exact le_top
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h0, EReal.top_upperAdd]; exact le_top

/-- Piecewise `if ... then ... else ⊤` rollout evaluation of `crossTimestepMpcParaHom`. -/
theorem crossTimestepMpcParaHom_apply_rollout_ite (F : ConvObj.mk n ⟶ ConvObj.mk n) (M : ℕ)
    (u : Fin (M + 2) → EuclideanSpace ℝ (Fin m)) (x₀ x_N : EuclideanSpace ℝ (Fin n)) :
    (crossTimestepMpcParaHom f_d ℓ hℓ g hg F M).hom
        (euclideanDirectSumEquiv (crossTimestepMpcParaHom f_d ℓ hℓ g hg F M).param.dim n
          (crossTimestepParamEquiv f_d ℓ hℓ g hg F M u, x₀), x_N) =
      (by
        classical
        exact if rolloutState (⇑f_d) x₀ u (Fin.last (M + 2)) = x_N ∧
            ∀ i : Fin (M + 2), g (rolloutState (⇑f_d) x₀ u i.castSucc, u i) ≤ 0 then
          EReal.upperAdd (mpcHorizonObjective ℓ (M + 2) (rolloutState (⇑f_d) x₀ u) u : EReal)
            (F (rolloutState (⇑f_d) x₀ u ⟨1, by omega⟩,
              rolloutState (⇑f_d) x₀ u ⟨M + 1, by omega⟩))
        else ⊤) := by
  classical
  convert (crossTimestepMpcParaHom_apply_rollout f_d ℓ hℓ g hg F M u x₀ x_N).trans
    (iInf_prop_eq_ite _ _)

/-- Periodicity specialization (`F = 𝟙 ⟨n⟩`): `crossTimestepMpcParaHom` evaluates to
`mpcHorizonObjective ℓ (M + 2)` guarded by feasibility and `x₁ = x_{M+1}`. -/
theorem crossTimestepMpcParaHom_id_apply_rollout (M : ℕ)
    (u : Fin (M + 2) → EuclideanSpace ℝ (Fin m)) (x₀ x_N : EuclideanSpace ℝ (Fin n)) :
    (crossTimestepMpcParaHom f_d ℓ hℓ g hg (𝟙 (ConvObj.mk n)) M).hom
        (euclideanDirectSumEquiv
          (crossTimestepMpcParaHom f_d ℓ hℓ g hg (𝟙 (ConvObj.mk n)) M).param.dim n
          (crossTimestepParamEquiv f_d ℓ hℓ g hg (𝟙 (ConvObj.mk n)) M u, x₀), x_N) =
      ⨅ (_ : rolloutState (⇑f_d) x₀ u (Fin.last (M + 2)) = x_N ∧
          (∀ i : Fin (M + 2), g (rolloutState (⇑f_d) x₀ u i.castSucc, u i) ≤ 0) ∧
          rolloutState (⇑f_d) x₀ u ⟨1, by omega⟩ = rolloutState (⇑f_d) x₀ u ⟨M + 1, by omega⟩),
        (mpcHorizonObjective ℓ (M + 2) (rolloutState (⇑f_d) x₀ u) u : EReal) := by
  classical
  rw [crossTimestepMpcParaHom_apply_rollout_ite]
  by_cases hfeas : rolloutState (⇑f_d) x₀ u (Fin.last (M + 2)) = x_N ∧
      ∀ i : Fin (M + 2), g (rolloutState (⇑f_d) x₀ u i.castSucc, u i) ≤ 0
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hfeas hc, conv_id_apply]
    by_cases hper : rolloutState (⇑f_d) x₀ u ⟨1, by omega⟩ =
        rolloutState (⇑f_d) x₀ u ⟨M + 1, by omega⟩
    · have hid : ConvexBifunction.id (EuclideanSpace ℝ (Fin n))
          (rolloutState (⇑f_d) x₀ u ⟨1, by omega⟩,
            rolloutState (⇑f_d) x₀ u ⟨M + 1, by omega⟩) = 0 := by
        rw [hper, ConvexBifunction.id_apply_self]
      rw [hid, EReal.upperAdd_zero, iInf_pos ⟨hfeas.1, hfeas.2, hper⟩]
    · rw [ConvexBifunction.id_apply_of_ne hper, EReal.upperAdd_top, iInf_neg fun h ↦ hper h.2.2]
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hfeas, iInf_neg fun h ↦ hfeas ⟨h.1, h.2.1⟩]

/-- Piecewise `if ... then ... else ⊤` evaluation of periodic `crossTimestepMpcParaHom`. -/
theorem crossTimestepMpcParaHom_id_apply_rollout_ite (M : ℕ)
    (u : Fin (M + 2) → EuclideanSpace ℝ (Fin m)) (x₀ x_N : EuclideanSpace ℝ (Fin n)) :
    (crossTimestepMpcParaHom f_d ℓ hℓ g hg (𝟙 (ConvObj.mk n)) M).hom
        (euclideanDirectSumEquiv
          (crossTimestepMpcParaHom f_d ℓ hℓ g hg (𝟙 (ConvObj.mk n)) M).param.dim n
          (crossTimestepParamEquiv f_d ℓ hℓ g hg (𝟙 (ConvObj.mk n)) M u, x₀), x_N) =
      (by
        classical
        exact if rolloutState (⇑f_d) x₀ u (Fin.last (M + 2)) = x_N ∧
            (∀ i : Fin (M + 2), g (rolloutState (⇑f_d) x₀ u i.castSucc, u i) ≤ 0) ∧
            rolloutState (⇑f_d) x₀ u ⟨1, by omega⟩ =
              rolloutState (⇑f_d) x₀ u ⟨M + 1, by omega⟩ then
          (mpcHorizonObjective ℓ (M + 2) (rolloutState (⇑f_d) x₀ u) u : EReal)
        else ⊤) := by
  classical
  convert (crossTimestepMpcParaHom_id_apply_rollout f_d ℓ hℓ g hg M u x₀ x_N).trans
    (iInf_prop_eq_ite _ _)

/-- Necessary and sufficient condition for periodic `crossTimestepMpcParaHom` to be finite. -/
theorem crossTimestepMpcParaHom_id_eq_coe_iff (M : ℕ)
    (u : Fin (M + 2) → EuclideanSpace ℝ (Fin m)) (x₀ x_N : EuclideanSpace ℝ (Fin n)) :
    (crossTimestepMpcParaHom f_d ℓ hℓ g hg (𝟙 (ConvObj.mk n)) M).hom
        (euclideanDirectSumEquiv
          (crossTimestepMpcParaHom f_d ℓ hℓ g hg (𝟙 (ConvObj.mk n)) M).param.dim n
          (crossTimestepParamEquiv f_d ℓ hℓ g hg (𝟙 (ConvObj.mk n)) M u, x₀), x_N) =
      (mpcHorizonObjective ℓ (M + 2) (rolloutState (⇑f_d) x₀ u) u : EReal) ↔
      rolloutState (⇑f_d) x₀ u (Fin.last (M + 2)) = x_N ∧
        (∀ i : Fin (M + 2), g (rolloutState (⇑f_d) x₀ u i.castSucc, u i) ≤ 0) ∧
        rolloutState (⇑f_d) x₀ u ⟨1, by omega⟩ =
          rolloutState (⇑f_d) x₀ u ⟨M + 1, by omega⟩ := by
  classical
  rw [crossTimestepMpcParaHom_id_apply_rollout_ite]; constructor
  · intro h; by_contra hc
    rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hc] at h; exact EReal.coe_ne_top _ h.symm
  · intro h; exact ite_eq_left_iff.mpr fun hc ↦ absurd h hc

end CrossTimestepMpc
end CrossTimestep

/-! ### Section 5.3: Utilizing hierarchical composition -/

section HierarchicalComposition

/-- Linear equivalence `(⟨m⟩ ⊗ ⟨n⟩).space ≃ₗ[ℝ] ℝ^n × ℝ^m` extracting `(x, u)` from `(u, x)`. -/
noncomputable def stageStateControlEquiv (m n : ℕ) :
    (ConvObj.mk m ⊗ ConvObj.mk n).space ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
  (euclideanDirectSumEquiv m n).symm.trans
    (LinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)))

/-- Unapplied definitional unfolding of `stageStateControlEquiv`. -/
theorem stageStateControlEquiv_def (m n : ℕ) :
    stageStateControlEquiv m n = (euclideanDirectSumEquiv m n).symm.trans
      (LinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n))) := by
  unfold stageStateControlEquiv; rfl

/-- Evaluating `stageStateControlEquiv m n` on `euclideanDirectSumEquiv m n (u, x)` returns
`(x, u)`. -/
@[simp]
theorem stageStateControlEquiv_apply (m n : ℕ)
    (u : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    stageStateControlEquiv m n (euclideanDirectSumEquiv m n (u, x)) = (x, u) := by
  simp [stageStateControlEquiv_def]

section Components

variable {n m p : ℕ}

/-- Elementary stage-cost morphism `(⟨m⟩ ⊗ ⟨n⟩) ⟶ ⟨0⟩` sending `((u, x), _)` to `(ℓ (x, u))`. -/
noncomputable def stageCostConvHom
    (ℓ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ) (hℓ : ConvexOn ℝ Set.univ ℓ) :
    (ConvObj.mk m ⊗ ConvObj.mk n) ⟶ ConvObj.mk 0 :=
  let L := (stageStateControlEquiv m n).toLinearMap.comp
    (LinearMap.fst ℝ (ConvObj.mk m ⊗ ConvObj.mk n).space (ConvObj.mk 0).space)
  euclideanBifunctionOfConvexOn (fun q ↦ ℓ (L q)) (hℓ.comp_linearMap L)

/-- Unapplied function coercion of `stageCostConvHom`. -/
theorem stageCostConvHom_def
    (ℓ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ) (hℓ : ConvexOn ℝ Set.univ ℓ) :
    ⇑(stageCostConvHom ℓ hℓ) = fun q ↦ (ℓ (stageStateControlEquiv m n q.1) : EReal) := by
  unfold stageCostConvHom; exact euclideanBifunctionOfConvexOn_def _ _

/-- Pointwise evaluation of `stageCostConvHom` on `(u, x)`. -/
@[simp]
theorem stageCostConvHom_apply
    (ℓ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ) (hℓ : ConvexOn ℝ Set.univ ℓ)
    (u : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin 0)) :
    stageCostConvHom ℓ hℓ (euclideanDirectSumEquiv m n (u, x), y₀) = (ℓ (x, u) : EReal) := by
  simpa using congr_fun (stageCostConvHom_def ℓ hℓ) (euclideanDirectSumEquiv m n (u, x), y₀)

/-- Elementary stage-constraint indicator morphism `(⟨m⟩ ⊗ ⟨n⟩) ⟶ ⟨0⟩` in `ConvObj`. -/
noncomputable def stageConstraintConvHom
    (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (hg : ConvexOn ℝ Set.univ g) :
    (ConvObj.mk m ⊗ ConvObj.mk n) ⟶ ConvObj.mk 0 :=
  let L := (stageStateControlEquiv m n).toLinearMap.comp
    (LinearMap.fst ℝ (ConvObj.mk m ⊗ ConvObj.mk n).space (ConvObj.mk 0).space)
  ConvexBifunction.ofConvexRel ((convex_sublevel_of_convexOn_euclidean g hg).linear_preimage L)

/-- Unapplied function coercion of `stageConstraintConvHom`. -/
theorem stageConstraintConvHom_def
    (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (hg : ConvexOn ℝ Set.univ g) :
    ⇑(stageConstraintConvHom g hg) = VariationalAnalysis.charIndicator
      {q : (ConvObj.mk m ⊗ ConvObj.mk n).space × (ConvObj.mk 0).space |
        g (stageStateControlEquiv m n q.1) ≤ 0} := by
  unfold stageConstraintConvHom; exact ConvexBifunction.ofConvexRel_def _

/-- Pointwise evaluation of `stageConstraintConvHom` on `(u, x)`. -/
@[simp]
theorem stageConstraintConvHom_apply
    (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (hg : ConvexOn ℝ Set.univ g)
    (u : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin 0)) :
    stageConstraintConvHom g hg (euclideanDirectSumEquiv m n (u, x), y₀) =
      VariationalAnalysis.charIndicator {xu | g xu ≤ 0} (x, u) := by
  rw [congr_fun (stageConstraintConvHom_def g hg) (euclideanDirectSumEquiv m n (u, x), y₀)]
  by_cases hgux : g (x, u) ≤ 0
  · have hm : (euclideanDirectSumEquiv m n (u, x), y₀) ∈
        {q : (ConvObj.mk m ⊗ ConvObj.mk n).space × (ConvObj.mk 0).space |
          g (stageStateControlEquiv m n q.1) ≤ 0} := by
      change g (stageStateControlEquiv m n (euclideanDirectSumEquiv m n (u, x))) ≤ 0
      simpa using hgux
    rw [VariationalAnalysis.charIndicator_of_mem hm, VariationalAnalysis.charIndicator_of_mem hgux]
  · have hnm : (euclideanDirectSumEquiv m n (u, x), y₀) ∉
        {q : (ConvObj.mk m ⊗ ConvObj.mk n).space × (ConvObj.mk 0).space |
          g (stageStateControlEquiv m n q.1) ≤ 0} := by
      change ¬ g (stageStateControlEquiv m n (euclideanDirectSumEquiv m n (u, x))) ≤ 0
      simpa using hgux
    rw [VariationalAnalysis.charIndicator_of_notMem hnm,
      VariationalAnalysis.charIndicator_of_notMem hgux]

/-- Elementary stage-dynamics indicator morphism `(⟨m⟩ ⊗ ⟨n⟩) ⟶ ⟨n⟩` in `ConvObj`. -/
noncomputable def stageDynamicsConvHom
    (f_d : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (ConvObj.mk m ⊗ ConvObj.mk n) ⟶ ConvObj.mk n :=
  ConvexBifunction.ofAffine (f_d.comp (stageStateControlEquiv m n).toLinearMap.toAffineMap)

/-- Unapplied definitional unfolding of `stageDynamicsConvHom`. -/
theorem stageDynamicsConvHom_def
    (f_d : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n)) :
    stageDynamicsConvHom f_d = ConvexBifunction.ofAffine
      (f_d.comp (stageStateControlEquiv m n).toLinearMap.toAffineMap) := by
  unfold stageDynamicsConvHom; rfl

/-- Pointwise evaluation of `stageDynamicsConvHom` on `(u, x)` and successor state `x'`. -/
@[simp]
theorem stageDynamicsConvHom_apply
    (f_d : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (x x' : EuclideanSpace ℝ (Fin n)) :
    stageDynamicsConvHom f_d (euclideanDirectSumEquiv m n (u, x), x') =
      VariationalAnalysis.charIndicator {x_next | x_next = f_d (x, u)} x' := by
  rw [stageDynamicsConvHom_def, ConvexBifunction.ofAffine_apply]
  have hfd : (f_d.comp (stageStateControlEquiv m n).toLinearMap.toAffineMap)
      (euclideanDirectSumEquiv m n (u, x)) = f_d (x, u) := by
    change f_d (stageStateControlEquiv m n (euclideanDirectSumEquiv m n (u, x))) = f_d (x, u)
    rw [stageStateControlEquiv_apply]
  rw [hfd]; split_ifs with hx
  · exact (VariationalAnalysis.charIndicator_of_mem hx).symm
  · exact (VariationalAnalysis.charIndicator_of_notMem hx).symm

end Components

section HierarchicalMpc

variable {n m p : ℕ}
  (f_d : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
  (ℓ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
  (hℓ : ConvexOn ℝ Set.univ ℓ)
  (g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
  (hg : ConvexOn ℝ Set.univ g)

/-- Hierarchical wiring of `stageCostConvHom`, `stageConstraintConvHom`, and
`stageDynamicsConvHom` into `(⟨m⟩ ⊗ ⟨n⟩) ⟶ ⟨n⟩`. -/
noncomputable def hierarchicalOneStepConvHom :
    (ConvObj.mk m ⊗ ConvObj.mk n) ⟶ ConvObj.mk n :=
  convDuplicate (m + n) ≫
    (convDuplicate (m + n) ⊗ₘ 𝟙 (ConvObj.mk m ⊗ ConvObj.mk n)) ≫
    ((stageCostConvHom ℓ hℓ ⊗ₘ stageConstraintConvHom g hg) ⊗ₘ stageDynamicsConvHom f_d) ≫
    (λ_ (ConvObj.mk n)).hom

/-- Unapplied definitional unfolding of `hierarchicalOneStepConvHom`. -/
theorem hierarchicalOneStepConvHom_def :
    hierarchicalOneStepConvHom f_d ℓ hℓ g hg = convDuplicate (m + n) ≫
      (convDuplicate (m + n) ⊗ₘ 𝟙 (ConvObj.mk m ⊗ ConvObj.mk n)) ≫
      ((stageCostConvHom ℓ hℓ ⊗ₘ stageConstraintConvHom g hg) ⊗ₘ stageDynamicsConvHom f_d) ≫
      (λ_ (ConvObj.mk n)).hom := by
  unfold hierarchicalOneStepConvHom; rfl

/-- Hierarchical wiring of stage cost, constraint, and dynamics recovers `oneStepConvHom`. -/
theorem hierarchicalOneStepConvHom_eq :
    hierarchicalOneStepConvHom f_d ℓ hℓ g hg = oneStepConvHom f_d ℓ hℓ g hg := by
  ext ⟨w, x'⟩; obtain ⟨⟨u, x⟩, rfl⟩ := (euclideanDirectSumEquiv m n).surjective w
  let Z : ConvObj := ConvObj.mk m ⊗ ConvObj.mk n
  let z : Z.space := euclideanDirectSumEquiv m n (u, x)
  let B₃ := ((stageCostConvHom ℓ hℓ ⊗ₘ stageConstraintConvHom g hg) ⊗ₘ stageDynamicsConvHom f_d) ≫
    (λ_ (ConvObj.mk n)).hom
  let B₂ := (convDuplicate (m + n) ⊗ₘ 𝟙 Z) ≫ B₃
  rw [oneStepConvHom_apply, oneStepRawBifunction_apply, oneStepStageTerm_eq_upperAdd]
  refine (congr_fun (congrArg DFunLike.coe (hierarchicalOneStepConvHom_def f_d ℓ hℓ g hg))
    (z, x')).trans ?_
  refine (conv_comp_tensor_apply (X₁ := ConvObj.mk (m + n)) (X₂ := ConvObj.mk (m + n))
    (convDuplicate (m + n)) B₂ z x').trans ?_
  rw [iInf_convDuplicate_upperAdd (m + n) z]
  refine (conv_comp_tensor_apply (X₁ := ConvObj.mk (m + n) ⊗ ConvObj.mk (m + n)) (X₂ := Z)
    (convDuplicate (m + n) ⊗ₘ 𝟙 Z) B₃ (euclideanDirectSumEquiv (m + n) (m + n) (z, z)) x').trans ?_
  have hd2 : ∀ (w₁ w₂ : EuclideanSpace ℝ (Fin (m + n))) (w₃ : Z.space),
      (convDuplicate (m + n) ⊗ₘ 𝟙 Z) (euclideanDirectSumEquiv (m + n) (m + n) (z, z),
        euclideanDirectSumEquiv (ConvObj.mk (m + n) ⊗ ConvObj.mk (m + n)).dim Z.dim
          (euclideanDirectSumEquiv (m + n) (m + n) (w₁, w₂), w₃)) =
      EReal.upperAdd (convDuplicate (m + n) (z, euclideanDirectSumEquiv (m + n) (m + n) (w₁, w₂)))
        (ConvexBifunction.id Z.space (z, w₃)) := fun w₁ w₂ w₃ ↦ by
    rw [conv_tensorHom_def]
    exact (convDirectSum_apply (convDuplicate (m + n)) (𝟙 Z) z z
      (euclideanDirectSumEquiv (m + n) (m + n) (w₁, w₂)) w₃).trans (by rw [conv_id_apply])
  have hstep2 : (⨅ (w₁₂ : (ConvObj.mk (m + n) ⊗ ConvObj.mk (m + n)).space) (w₃ : Z.space),
      EReal.upperAdd ((convDuplicate (m + n) ⊗ₘ 𝟙 Z)
        (euclideanDirectSumEquiv (m + n) (m + n) (z, z),
          euclideanDirectSumEquiv (ConvObj.mk (m + n) ⊗ ConvObj.mk (m + n)).dim Z.dim (w₁₂, w₃)))
        (B₃ (euclideanDirectSumEquiv (ConvObj.mk (m + n) ⊗ ConvObj.mk (m + n)).dim Z.dim
          (w₁₂, w₃), x'))) =
      B₃ (euclideanDirectSumEquiv (ConvObj.mk (m + n) ⊗ ConvObj.mk (m + n)).dim Z.dim
        (euclideanDirectSumEquiv (m + n) (m + n) (z, z), z), x') := by
    rw [← (euclideanDirectSumEquiv (m + n) (m + n)).toEquiv.iInf_comp (g := fun w₁₂ ↦
      ⨅ w₃ : Z.space, EReal.upperAdd ((convDuplicate (m + n) ⊗ₘ 𝟙 Z)
        (euclideanDirectSumEquiv (m + n) (m + n) (z, z),
          euclideanDirectSumEquiv (ConvObj.mk (m + n) ⊗ ConvObj.mk (m + n)).dim Z.dim (w₁₂, w₃)))
        (B₃ (euclideanDirectSumEquiv (ConvObj.mk (m + n) ⊗ ConvObj.mk (m + n)).dim Z.dim
          (w₁₂, w₃), x'))), iInf_prod]
    simp only [LinearEquiv.coe_toEquiv]; simp_rw [hd2]
    classical
    refine le_antisymm ?_ (le_iInf fun w₁ ↦ le_iInf fun w₂ ↦ le_iInf fun w₃ ↦ ?_)
    · refine (iInf_le _ z).trans ((iInf_le _ z).trans ((iInf_le _ z).trans ?_))
      rw [convDuplicate_apply, ConvexBifunction.id_apply_self, EReal.upperAdd_zero]
      split_ifs with hself
      · rw [EReal.zero_upperAdd]
      · exact False.elim (hself ⟨rfl, rfl⟩)
    · rw [convDuplicate_apply]; split_ifs with hw12
      · obtain ⟨rfl, rfl⟩ := hw12
        by_cases hw3 : z = w₃
        · subst hw3; rw [ConvexBifunction.id_apply_self, EReal.upperAdd_zero, EReal.zero_upperAdd]
        · rw [ConvexBifunction.id_apply_of_ne hw3, EReal.upperAdd_top, EReal.top_upperAdd]
          exact le_top
      · rw [EReal.top_upperAdd, EReal.top_upperAdd]; exact le_top
  rw [hstep2]
  refine (conv_comp_tensor_apply (X₁ := ConvObj.mk 0 ⊗ ConvObj.mk 0) (X₂ := ConvObj.mk n)
    ((stageCostConvHom ℓ hℓ ⊗ₘ stageConstraintConvHom g hg) ⊗ₘ stageDynamicsConvHom f_d)
    (λ_ (ConvObj.mk n)).hom (euclideanDirectSumEquiv (ConvObj.mk (m + n) ⊗ ConvObj.mk (m + n)).dim
      Z.dim (euclideanDirectSumEquiv (m + n) (m + n) (z, z), z)) x').trans ?_
  have hd3 : ∀ (y₀ : (ConvObj.mk 0 ⊗ ConvObj.mk 0).space) (y : EuclideanSpace ℝ (Fin n)),
      ((stageCostConvHom ℓ hℓ ⊗ₘ stageConstraintConvHom g hg) ⊗ₘ stageDynamicsConvHom f_d)
        (euclideanDirectSumEquiv (ConvObj.mk (m + n) ⊗ ConvObj.mk (m + n)).dim Z.dim
          (euclideanDirectSumEquiv (m + n) (m + n) (z, z), z),
          euclideanDirectSumEquiv (ConvObj.mk 0 ⊗ ConvObj.mk 0).dim n (y₀, y)) =
      EReal.upperAdd (EReal.upperAdd (ℓ (x, u) : EReal)
        (VariationalAnalysis.charIndicator {x_next | x_next = f_d (x, u)} y))
        (VariationalAnalysis.charIndicator {xu | g xu ≤ 0} (x, u)) := fun y₀ y ↦ by
    rw [(euclideanSpace_fin_zero_eq_zero y₀).trans (euclideanSpace_fin_zero_eq_zero _).symm,
      conv_tensorHom_def, conv_tensorHom_def]
    refine (convDirectSum_apply
      (convDirectSum (stageCostConvHom ℓ hℓ) (stageConstraintConvHom g hg))
      (stageDynamicsConvHom f_d) (euclideanDirectSumEquiv (m + n) (m + n) (z, z)) z
      (euclideanDirectSumEquiv 0 0 (0, 0)) y).trans ?_
    rw [show convDirectSum (stageCostConvHom ℓ hℓ) (stageConstraintConvHom g hg)
        (euclideanDirectSumEquiv (m + n) (m + n) (z, z), euclideanDirectSumEquiv 0 0 (0, 0)) = _
      from convDirectSum_apply (stageCostConvHom ℓ hℓ) (stageConstraintConvHom g hg) z z 0 0,
      stageCostConvHom_apply, stageConstraintConvHom_apply, stageDynamicsConvHom_apply,
      EReal.upperAdd_right_comm]
  have hlu : ∀ (y₀ : (ConvObj.mk 0 ⊗ ConvObj.mk 0).space) (y : EuclideanSpace ℝ (Fin n)),
      (λ_ (ConvObj.mk n)).hom
        (euclideanDirectSumEquiv (ConvObj.mk 0 ⊗ ConvObj.mk 0).dim n (y₀, y), x') =
      ConvexBifunction.id (EuclideanSpace ℝ (Fin n)) (y, x') :=
    fun y₀ y ↦ leftUnitor_hom_apply_directSum n y₀ y x'
  simp_rw [hd3, hlu]
  classical
  refine le_antisymm ((iInf_le _ 0).trans ((iInf_le _ x').trans
      (by rw [ConvexBifunction.id_apply_self, EReal.upperAdd_zero])))
    (le_iInf fun _ ↦ le_iInf fun y ↦ ?_)
  by_cases hy : y = x'
  · subst hy; rw [ConvexBifunction.id_apply_self, EReal.upperAdd_zero]
  · rw [ConvexBifunction.id_apply_of_ne hy, EReal.upperAdd_top]; exact le_top

/-- Packaging `hierarchicalOneStepConvHom` with parameter space `⟨m⟩` yields `oneStepParaHom`. -/
theorem paraConvHom_hierarchicalOneStepConvHom :
    paraConvHom ⟨m⟩ (hierarchicalOneStepConvHom f_d ℓ hℓ g hg) =
      oneStepParaHom f_d ℓ hℓ g hg := by
  rw [hierarchicalOneStepConvHom_eq, ← oneStepParaHom_def]

end HierarchicalMpc
end HierarchicalComposition
end Papers.arxiv_2305_03820
