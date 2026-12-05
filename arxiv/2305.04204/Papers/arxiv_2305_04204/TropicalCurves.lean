module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Song JuAe, "Congruences on tropical
   rational function semifields and tropical curves", arXiv:2305.04204,
   https://arxiv.org/abs/2305.04204. Original paper copyright (c) 2023 Song JuAe, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04204.Congruences
public import PaperLib.AlgebraicGeometry.Tropical.Curve.Basic
public import PaperLib.AlgebraicGeometry.Tropical.Curve.ChipFiring
public import PaperLib.AlgebraicGeometry.Tropical.Curve.FiniteGeneration

/-!
# Tropical Curves and Rational Function Semifields (`arXiv:2305.04204`, Section 3.10–3.14)

Formalization of Remark 3.10 through Example 3.14 (`main.tex:410-546`) of Song JuAe,
*Congruences on tropical rational function semifields and tropical curves* (`arXiv:2305.04204`):
evaluation homomorphisms from `TropRatFunc n` into `Γ.RatFunc`, coordinate maps on tropical curves,
the behavior at infinity of generating sets, geometric properties of the coordinate map (continuity,
vanishing congruence, closed embedding, injectivity, and local lattice isometry), non-isomorphism of
`TropRatFunc n` (`n ≥ 2`) with `Γ.RatFunc`, and Example 3.14 (including the discontinuity
counterexample for the verbatim formula and the repaired continuous version).

## Main declarations

* `Papers.arxiv_2305_04204.curveEvalHom`: induced `Trop`-algebra homomorphism
  `TropRatFunc n →ₐ[Trop] Γ.RatFunc`.
* `Papers.arxiv_2305_04204.curveCoordMap`: coordinate map `θ : Γ.graph.Point → Fin n → ℝ`.
* `Papers.arxiv_2305_04204.GeneratesRatFunc`,
  `Papers.arxiv_2305_04204.generatesRatFunc_iff_surjective_curveEvalHom`: semifield generation
  predicate `Rat(Γ) = T(f₁, ..., fₙ)` and equivalence with surjectivity of `curveEvalHom`.
* `Papers.arxiv_2305_04204.remark_3_10`: Remark 3.10 (`rem1`, `main.tex:413-419`).
* `Papers.arxiv_2305_04204.lemma_3_11`: Lemma 3.11 (`lemma4`, `main.tex:421-443`).
* `Papers.arxiv_2305_04204.prop_3_12_part1`–`prop_3_12_part5`, `prop_3_12`: Proposition 3.12
  (`prop2`, `main.tex:454-522`).
* `Papers.arxiv_2305_04204.cor_3_13`: Corollary 3.13 (`main.tex:524-531`).
* `Papers.arxiv_2305_04204.example_3_14_verbatim_f2`,
  `Papers.arxiv_2305_04204.example_3_14_verbatim_not_continuous`,
  `Papers.arxiv_2305_04204.example_3_14_f1`, `Papers.arxiv_2305_04204.example_3_14_f2`,
  `Papers.arxiv_2305_04204.example_3_14`: Example 3.14 (`ex1`, `main.tex:535-546`) with both the
  verbatim discontinuity counterexample and the repaired continuous construction.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_04204

open AlgebraicGeometry.Tropical PaperLib.AlgebraicGeometry.Tropical Filter Topology

section EvaluationAndCoordinateMap

variable {V BEdge Ray : Type*}

/-! ### Evaluation homomorphism, coordinate map, and semifield generation (`main.tex:410-453`) -/

/-- The `Trop`-algebra homomorphism `ψ : TropRatFunc n →ₐ[Trop] Γ.RatFunc` induced by sending
each coordinate `X i` to a nonzero rational function `f i ∈ Γ.RatFunc` (`main.tex:421-443`). -/
noncomputable def curveEvalHom (Γ : TropicalCurve V BEdge Ray) {n : ℕ}
    (f : Fin n → Γ.RatFunc) (hf : ∀ i, f i ≠ 0) :
    TropRatFunc n →ₐ[Trop] Γ.RatFunc :=
  TropicalCurve.RatFunc.evalHomOfFin Γ f hf

/-- Definitional unfolding of `curveEvalHom`. -/
theorem curveEvalHom_def (Γ : TropicalCurve V BEdge Ray) {n : ℕ}
    (f : Fin n → Γ.RatFunc) (hf : ∀ i, f i ≠ 0) :
    curveEvalHom Γ f hf = TropicalCurve.RatFunc.evalHomOfFin Γ f hf := by
  rfl

/-- Evaluating `curveEvalHom` at the `i`-th coordinate returns `f i`. -/
@[simp]
theorem curveEvalHom_X (Γ : TropicalCurve V BEdge Ray) {n : ℕ}
    (f : Fin n → Γ.RatFunc) (hf : ∀ i, f i ≠ 0) (i : Fin n) :
    curveEvalHom Γ f hf (Tropical.RatFunc.X i) = f i :=
  TropicalCurve.RatFunc.evalHomOfFin_X Γ f hf i

/-- Evaluating `curveEvalHom` at a tropical scalar returns the corresponding constant function. -/
@[simp]
theorem curveEvalHom_C (Γ : TropicalCurve V BEdge Ray) {n : ℕ}
    (f : Fin n → Γ.RatFunc) (hf : ∀ i, f i ≠ 0) (c : Trop) :
    curveEvalHom Γ f hf (Tropical.RatFunc.C (Fin n) c) = algebraMap Trop Γ.RatFunc c :=
  TropicalCurve.RatFunc.evalHomOfFin_C Γ f hf c

/-- Uniqueness of `curveEvalHom`: any `Trop`-algebra homomorphism mapping `X i` to `f i`
equals `curveEvalHom Γ f hf`. -/
theorem curveEvalHom_unique (Γ : TropicalCurve V BEdge Ray) {n : ℕ}
    (f : Fin n → Γ.RatFunc) (hf : ∀ i, f i ≠ 0)
    {ψ : TropRatFunc n →ₐ[Trop] Γ.RatFunc}
    (hψ : ∀ i, ψ (Tropical.RatFunc.X i) = f i) :
    ψ = curveEvalHom Γ f hf :=
  TropicalCurve.RatFunc.evalHomOfFin_unique Γ f hf hψ

/-- The coordinate map `θ : Γ.graph.Point → Fin n → ℝ` sending `x` to `(f₁(x), ..., fₙ(x))`
(`main.tex:451`). -/
noncomputable def curveCoordMap (Γ : TropicalCurve V BEdge Ray) {n : ℕ}
    (f : Fin n → Γ.RatFunc) (x : Γ.graph.Point) : Fin n → ℝ :=
  fun i ↦ (MaxTropical.untrop (TropicalCurve.RatFunc.evalFinite x (f i))).unbotD 0

/-- Definitional unfolding of `curveCoordMap`. -/
theorem curveCoordMap_def (Γ : TropicalCurve V BEdge Ray) {n : ℕ}
    (f : Fin n → Γ.RatFunc) (x : Γ.graph.Point) :
    curveCoordMap Γ f x =
      fun i ↦ (MaxTropical.untrop (TropicalCurve.RatFunc.evalFinite x (f i))).unbotD 0 := by
  rfl

/-- Coordinatewise evaluation of `curveCoordMap`. -/
@[simp]
theorem curveCoordMap_apply (Γ : TropicalCurve V BEdge Ray) {n : ℕ}
    (f : Fin n → Γ.RatFunc) (x : Γ.graph.Point) (i : Fin n) :
    curveCoordMap Γ f x i =
      (MaxTropical.untrop (TropicalCurve.RatFunc.evalFinite x (f i))).unbotD 0 := by
  rfl

private lemma curveCoordMap_eq_val_of_finite (Γ : TropicalCurve V BEdge Ray) {n : ℕ}
    (f : Fin n → Γ.RatFunc) {i : Fin n} {val : Γ.graph.Point → ℝ}
    {hPIA : Γ.graph.IsPiecewiseIntegralAffine val} (hfi : f i = .finite val hPIA)
    (x : Γ.graph.Point) :
    curveCoordMap Γ f x i = val x := by
  simp [curveCoordMap_apply, hfi]

private lemma evalExt_finite_eq_curveCoordMap (Γ : TropicalCurve V BEdge Ray) {n : ℕ}
    (f : Fin n → Γ.RatFunc) (hf : ∀ i, f i ≠ 0) (x : Γ.graph.Point) (i : Fin n) :
    (f i).evalExt (.finite x) = (curveCoordMap Γ f x i : EReal) := by
  cases hfi : f i with
  | bot => exact absurd (hfi.trans TropicalCurve.RatFunc.zero_eq_bot.symm) (hf i)
  | finite val hPIA =>
    rw [TropicalCurve.RatFunc.evalExt_finite_point, curveCoordMap_eq_val_of_finite Γ f hfi]

private lemma trop_coe_ne_zero (r : ℝ) : MaxTropical.trop (r : WithBot ℝ) ≠ (0 : Trop) := by
  intro h
  have := congrArg MaxTropical.untrop h
  exact WithBot.coe_ne_bot this

/-- The family `f : Fin n → Γ.RatFunc` *generates `Γ.RatFunc` as a semifield over `Trop`*
(`Rat(Γ) = T(f₁, ..., fₙ)`, `main.tex:411`) if every subset of `Γ.RatFunc` containing `Trop` and
each `f i` and closed under `+`, `*`, and `⁻¹` is all of `Γ.RatFunc`. -/
def GeneratesRatFunc (Γ : TropicalCurve V BEdge Ray) {n : ℕ}
    (f : Fin n → Γ.RatFunc) : Prop :=
  ∀ S : Set Γ.RatFunc,
    (∀ t : Trop, algebraMap Trop Γ.RatFunc t ∈ S) →
    (∀ i, f i ∈ S) →
    (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) →
    (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) →
    (∀ a ∈ S, a⁻¹ ∈ S) →
    ∀ g : Γ.RatFunc, g ∈ S

/-- Definitional unfolding of `GeneratesRatFunc`. -/
theorem generatesRatFunc_def (Γ : TropicalCurve V BEdge Ray) {n : ℕ}
    (f : Fin n → Γ.RatFunc) :
    GeneratesRatFunc Γ f =
      (∀ S : Set Γ.RatFunc,
        (∀ t : Trop, algebraMap Trop Γ.RatFunc t ∈ S) →
        (∀ i, f i ∈ S) →
        (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) →
        (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) →
        (∀ a ∈ S, a⁻¹ ∈ S) →
        ∀ g : Γ.RatFunc, g ∈ S) := by
  rfl

/-- Equivalence characterization of `GeneratesRatFunc`. -/
theorem generatesRatFunc_iff (Γ : TropicalCurve V BEdge Ray) {n : ℕ}
    (f : Fin n → Γ.RatFunc) :
    GeneratesRatFunc Γ f ↔
      ∀ S : Set Γ.RatFunc,
        (∀ t : Trop, algebraMap Trop Γ.RatFunc t ∈ S) →
        (∀ i, f i ∈ S) →
        (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) →
        (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) →
        (∀ a ∈ S, a⁻¹ ∈ S) →
        ∀ g : Γ.RatFunc, g ∈ S := by
  rfl

private lemma algHom_map_inv₀ {K L : Type*} [Semifield K] [Semifield L]
    [Algebra Trop K] [Algebra Trop L] (φ : K →ₐ[Trop] L) (a : K) :
    φ a⁻¹ = (φ a)⁻¹ := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hmul : φ a * φ a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ha, map_one]
    exact eq_inv_of_mul_eq_one_right hmul

/-- A finite family of nonzero rational functions generates `Γ.RatFunc` as a semifield over `Trop`
if and only if the induced homomorphism `curveEvalHom Γ f hf` is surjective. -/
theorem generatesRatFunc_iff_surjective_curveEvalHom (Γ : TropicalCurve V BEdge Ray) {n : ℕ}
    (f : Fin n → Γ.RatFunc) (hf : ∀ i, f i ≠ 0) :
    GeneratesRatFunc Γ f ↔ Function.Surjective (curveEvalHom Γ f hf) := by
  let ψ := curveEvalHom Γ f hf
  constructor
  · intro hgen g
    refine hgen (Set.range ψ)
      (fun t ↦ ⟨algebraMap Trop (TropRatFunc n) t, AlgHom.commutes ψ t⟩)
      (fun i ↦ ⟨Tropical.RatFunc.X i, curveEvalHom_X Γ f hf i⟩)
      (fun _ ⟨a, ha⟩ _ ⟨b, hb⟩ ↦ ⟨a + b, by rw [map_add, ha, hb]⟩)
      (fun _ ⟨a, ha⟩ _ ⟨b, hb⟩ ↦ ⟨a * b, by rw [map_mul, ha, hb]⟩)
      (fun _ ⟨a, ha⟩ ↦ ⟨a⁻¹, by rw [algHom_map_inv₀, ha]⟩) g
  · intro hsurj S hSconst hSf hSadd hSmul hSinv g
    obtain ⟨h, rfl⟩ := hsurj g
    have hpoly : ∀ p : TropPoly n,
        ψ (Tropical.RatFunc.ofPolyFunc (Fin n) (Tropical.polyFuncMk (Fin n) p)) ∈ S := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a =>
        have hC : Tropical.RatFunc.ofPolyFunc (Fin n)
            (Tropical.polyFuncMk (Fin n) (MvPolynomial.C a)) =
            algebraMap Trop (TropRatFunc n) a := by
          change Tropical.RatFunc.ofPolyFunc (Fin n)
            (Tropical.polyFuncMk (Fin n) (algebraMap Trop (TropPoly n) a)) = _
          rw [AlgHom.commutes, AlgHom.commutes]
        rw [hC, AlgHom.commutes]
        exact hSconst a
      | add p q hp hq =>
        rw [map_add, map_add, map_add]
        exact hSadd _ hp _ hq
      | mul_X p i hp =>
        rw [map_mul, map_mul, map_mul, ← Tropical.RatFunc.X_def, curveEvalHom_X]
        exact hSmul _ hp _ (hSf i)
    have hpf : ∀ q : TropPolyFunc n, ψ (Tropical.RatFunc.ofPolyFunc (Fin n) q) ∈ S := by
      intro q
      obtain ⟨p, rfl⟩ := Tropical.polyFuncMk_surjective (Fin n) q
      exact hpoly p
    obtain ⟨a, b, _, rfl⟩ := Tropical.RatFunc.exists_eq_div h
    rw [div_eq_mul_inv, map_mul, algHom_map_inv₀]
    exact hSmul _ (hpf a) _ (hSinv _ (hpf b))

/-! ### Remark 3.10 (`rem1`, `main.tex:413-419`) -/

private lemma tendsto_evalExt_rayMap_of_finite (Γ : TropicalCurve V BEdge Ray)
    {val : Γ.graph.Point → ℝ} (hPIA : Γ.graph.IsPiecewiseIntegralAffine val) (r : Ray) :
    Tendsto (fun t : ℝ ↦ (val (Γ.graph.rayMap r t) : EReal)) atTop
      (𝓝 ((TropicalCurve.RatFunc.finite val hPIA).evalExt (.infty r))) := by
  rw [TropicalCurve.RatFunc.evalExt_def]
  exact TropicalCurve.RatFunc.tendsto_rayLimit (hPIA.isPiecewiseAffine.2 r)

private lemma tendsto_real_of_evalExt_eq_coe (Γ : TropicalCurve V BEdge Ray)
    {val : Γ.graph.Point → ℝ} (hPIA : Γ.graph.IsPiecewiseIntegralAffine val) (r : Ray) {c : ℝ}
    (hc : (TropicalCurve.RatFunc.finite val hPIA).evalExt (.infty r) = (c : EReal)) :
    Tendsto (fun t : ℝ ↦ val (Γ.graph.rayMap r t)) atTop (𝓝 c) := by
  have h := tendsto_evalExt_rayMap_of_finite Γ hPIA r
  rw [hc] at h
  exact EReal.tendsto_coe.mp h

/-- **Remark 3.10** (`rem1`, `main.tex:413-419`): if `f₁, ..., fₙ ∈ Γ.RatFunc \ {0}` generate
`Γ.RatFunc` (equivalently `curveEvalHom Γ f hf` is surjective), then at every point at infinity
`r : Ray`, at least one `f i` takes the value `+∞` (`⊤`) or `-∞` (`⊥`). -/
theorem remark_3_10 (Γ : TropicalCurve V BEdge Ray) {n : ℕ}
    (f : Fin n → Γ.RatFunc) (hf : ∀ i, f i ≠ 0)
    (hsurj : Function.Surjective (curveEvalHom Γ f hf)) (r : Ray) :
    ∃ i : Fin n, (f i).evalExt (.infty r) = ⊤ ∨ (f i).evalExt (.infty r) = ⊥ := by
  by_contra hfin
  push Not at hfin
  let S : Set Γ.RatFunc := {g | g = 0 ∨ ∃ c : ℝ, g.evalExt (.infty r) = (c : EReal)}
  have hgen : GeneratesRatFunc Γ f :=
    (generatesRatFunc_iff_surjective_curveEvalHom Γ f hf).mpr hsurj
  have hall : ∀ g : Γ.RatFunc, g ∈ S := by
    refine hgen S ?_ ?_ ?_ ?_ ?_
    · intro t
      change TropicalCurve.RatFunc.ofScalarHom Γ t ∈ S
      rw [TropicalCurve.RatFunc.ofScalarHom_apply]
      cases MaxTropical.untrop t with
      | bot => exact Or.inl TropicalCurve.RatFunc.zero_eq_bot.symm
      | coe c => exact Or.inr ⟨c, TropicalCurve.RatFunc.evalExt_const c (.infty r)⟩
    · intro i
      obtain ⟨htop, hbot⟩ := hfin i
      exact Or.inr ⟨((f i).evalExt (.infty r)).toReal, (EReal.coe_toReal htop hbot).symm⟩
    · intro a ha b hb
      rcases ha with rfl | ⟨ca, hca⟩
      · simpa only [zero_add] using hb
      rcases hb with rfl | ⟨cb, hcb⟩
      · rw [add_zero]; exact Or.inr ⟨ca, hca⟩
      cases a with
      | bot => rw [TropicalCurve.RatFunc.evalExt_bot] at hca; exact absurd hca (EReal.bot_ne_coe _)
      | finite va haPIA =>
        cases b with
        | bot =>
          rw [TropicalCurve.RatFunc.evalExt_bot] at hcb; exact absurd hcb (EReal.bot_ne_coe _)
        | finite vb hbPIA =>
          refine Or.inr ⟨max ca cb, ?_⟩
          rw [TropicalCurve.RatFunc.finite_add_finite]
          exact tendsto_nhds_unique
            (tendsto_evalExt_rayMap_of_finite Γ (isPiecewiseIntegralAffine_max haPIA hbPIA) r)
            (EReal.tendsto_coe.mpr ((tendsto_real_of_evalExt_eq_coe Γ haPIA r hca).max
              (tendsto_real_of_evalExt_eq_coe Γ hbPIA r hcb)))
    · intro a ha b hb
      rcases ha with rfl | ⟨ca, hca⟩
      · exact Or.inl (zero_mul b)
      rcases hb with rfl | ⟨cb, hcb⟩
      · exact Or.inl (mul_zero a)
      cases a with
      | bot => rw [TropicalCurve.RatFunc.evalExt_bot] at hca; exact absurd hca (EReal.bot_ne_coe _)
      | finite va haPIA =>
        cases b with
        | bot =>
          rw [TropicalCurve.RatFunc.evalExt_bot] at hcb; exact absurd hcb (EReal.bot_ne_coe _)
        | finite vb hbPIA =>
          refine Or.inr ⟨ca + cb, ?_⟩
          rw [TropicalCurve.RatFunc.finite_mul_finite]
          exact tendsto_nhds_unique
            (tendsto_evalExt_rayMap_of_finite Γ (haPIA.add hbPIA) r)
            (EReal.tendsto_coe.mpr ((tendsto_real_of_evalExt_eq_coe Γ haPIA r hca).add
              (tendsto_real_of_evalExt_eq_coe Γ hbPIA r hcb)))
    · intro a ha
      rcases ha with rfl | ⟨ca, hca⟩
      · exact Or.inl inv_zero
      cases a with
      | bot => rw [TropicalCurve.RatFunc.evalExt_bot] at hca; exact absurd hca (EReal.bot_ne_coe _)
      | finite va haPIA =>
        refine Or.inr ⟨-ca, ?_⟩
        rw [TropicalCurve.RatFunc.inv_finite]
        exact tendsto_nhds_unique
          (tendsto_evalExt_rayMap_of_finite Γ haPIA.neg r)
          (EReal.tendsto_coe.mpr (tendsto_real_of_evalExt_eq_coe Γ haPIA r hca).neg)
  have : Nonempty V := Γ.isConnected.1
  obtain ⟨x₀⟩ : Nonempty Γ.graph.Point := inferInstance
  rcases hall (Γ.chipFiringPointInf x₀) with h0 | ⟨c, hc⟩
  · rw [TropicalCurve.chipFiringPointInf_def, TropicalCurve.RatFunc.zero_eq_bot] at h0
    cases h0
  · rw [TropicalCurve.chipFiringPointInf_evalExt_infty] at hc
    exact EReal.bot_ne_coe c hc

/-! ### Lemma 3.11 (`lemma4`, `main.tex:421-443`) -/

/-- **Lemma 3.11** (`lemma4`, `main.tex:421-443`): the assignment `X i ↦ f i` induces a unique
`Trop`-algebra homomorphism `ψ : TropRatFunc n →ₐ[Trop] Γ.RatFunc`, which is surjective whenever
`f₁, ..., fₙ` generate `Γ.RatFunc` as a semifield over `Trop`. -/
theorem lemma_3_11 (Γ : TropicalCurve V BEdge Ray) {n : ℕ}
    (f : Fin n → Γ.RatFunc) (hf : ∀ i, f i ≠ 0) :
    (∃ ψ : TropRatFunc n →ₐ[Trop] Γ.RatFunc,
      (∀ i, ψ (Tropical.RatFunc.X i) = f i) ∧
      (∀ ψ' : TropRatFunc n →ₐ[Trop] Γ.RatFunc,
        (∀ i, ψ' (Tropical.RatFunc.X i) = f i) → ψ' = ψ)) ∧
    (GeneratesRatFunc Γ f → Function.Surjective (curveEvalHom Γ f hf)) :=
  ⟨⟨curveEvalHom Γ f hf, curveEvalHom_X Γ f hf,
      fun _ hψ' ↦ curveEvalHom_unique Γ f hf hψ'⟩,
    (generatesRatFunc_iff_surjective_curveEvalHom Γ f hf).mp⟩

/-! ### Proposition 3.12 (`prop2`, `main.tex:454-522`) -/

/-- **Proposition 3.12, part (1)** (`prop2`, `main.tex:458`): for every `g ∈ TropRatFunc n` and
finite point `x ∈ Γ.graph.Point`, `(ψ g)(x) = g(θ(x))`. -/
theorem prop_3_12_part1 (Γ : TropicalCurve V BEdge Ray) {n : ℕ}
    (f : Fin n → Γ.RatFunc) (hf : ∀ i, f i ≠ 0)
    (g : TropRatFunc n) (x : Γ.graph.Point) :
    TropicalCurve.RatFunc.evalFinite x (curveEvalHom Γ f hf g) =
      Tropical.RatFunc.evalReal (curveCoordMap Γ f x) g :=
  TropicalCurve.RatFunc.evalFinite_evalHomOfFin Γ f hf x g

/-- **Proposition 3.12, part (2)** (`prop2`, `main.tex:460`): the image of the coordinate map `θ`
is contained in the congruence variety `V = congruenceVariety (RingCon.ker ψ.toRingHom)`. -/
theorem prop_3_12_part2 (Γ : TropicalCurve V BEdge Ray) {n : ℕ}
    (f : Fin n → Γ.RatFunc) (hf : ∀ i, f i ≠ 0) :
    Set.range (curveCoordMap Γ f) ⊆
      congruenceVariety (RingCon.ker (curveEvalHom Γ f hf).toRingHom) := by
  rintro _ ⟨x, rfl⟩
  rw [Tropical.RatFunc.mem_congruenceVariety_iff]
  intro g₁ g₂ hrel
  change curveEvalHom Γ f hf g₁ = curveEvalHom Γ f hf g₂ at hrel
  rw [← prop_3_12_part1 Γ f hf g₁ x, ← prop_3_12_part1 Γ f hf g₂ x, hrel]

/-- **Proposition 3.12, part (3)** (`prop2`, `main.tex:462`): the coordinate map
`θ : Γ.graph.Point → Fin n → ℝ` is continuous. -/
theorem prop_3_12_part3 (Γ : TropicalCurve V BEdge Ray) {n : ℕ}
    (f : Fin n → Γ.RatFunc) (hf : ∀ i, f i ≠ 0) :
    Continuous (curveCoordMap Γ f) := by
  have := Γ.finiteBEdge
  have := Γ.finiteRay
  refine continuous_pi fun i ↦ ?_
  cases hfi : f i with
  | bot => exact absurd (hfi.trans TropicalCurve.RatFunc.zero_eq_bot.symm) (hf i)
  | finite val hPIA =>
    have hfun : (fun x ↦ curveCoordMap Γ f x i) = val :=
      funext fun x ↦ curveCoordMap_eq_val_of_finite Γ f hfi x
    rw [hfun]
    exact hPIA.isPiecewiseAffine.continuous

/-- **Proposition 3.12, part (4)** (`prop2`, `main.tex:464`): the kernel congruence of `ψ`
coincides with the vanishing congruence `vanishingCon V` of `V = V(Ker ψ)`. -/
theorem prop_3_12_part4 (Γ : TropicalCurve V BEdge Ray) {n : ℕ}
    (f : Fin n → Γ.RatFunc) (hf : ∀ i, f i ≠ 0) :
    RingCon.ker (curveEvalHom Γ f hf).toRingHom =
      vanishingCon (congruenceVariety (RingCon.ker (curveEvalHom Γ f hf).toRingHom)) := by
  refine le_antisymm (Tropical.RatFunc.le_vanishingCon_congruenceVariety _) ?_
  intro g₁ g₂ hrel
  change curveEvalHom Γ f hf g₁ = curveEvalHom Γ f hf g₂
  refine TropicalCurve.RatFunc.ext_finite fun x ↦ ?_
  rw [prop_3_12_part1 Γ f hf g₁ x, prop_3_12_part1 Γ f hf g₂ x]
  exact (Tropical.RatFunc.vanishingCon_apply _ g₁ g₂).mp hrel
    (curveCoordMap Γ f x) (prop_3_12_part2 Γ f hf ⟨x, rfl⟩)

private lemma ker_curveEvalHom_eq_vanishingCon_range (Γ : TropicalCurve V BEdge Ray) {n : ℕ}
    (f : Fin n → Γ.RatFunc) (hf : ∀ i, f i ≠ 0) :
    RingCon.ker (curveEvalHom Γ f hf).toRingHom = vanishingCon (Set.range (curveCoordMap Γ f)) := by
  ext g₁ g₂
  change curveEvalHom Γ f hf g₁ = curveEvalHom Γ f hf g₂ ↔ _
  rw [Tropical.RatFunc.vanishingCon_apply]
  constructor
  · rintro h _ ⟨x, rfl⟩
    rw [← prop_3_12_part1 Γ f hf g₁ x, ← prop_3_12_part1 Γ f hf g₂ x, h]
  · intro h
    refine TropicalCurve.RatFunc.ext_finite fun x ↦ ?_
    rw [prop_3_12_part1 Γ f hf g₁ x, prop_3_12_part1 Γ f hf g₂ x]
    exact h (curveCoordMap Γ f x) ⟨x, rfl⟩

private lemma congruenceVariety_ker_eq_range_of_isClosed (Γ : TropicalCurve V BEdge Ray) {n : ℕ}
    (f : Fin n → Γ.RatFunc) (hf : ∀ i, f i ≠ 0)
    (hclosed : IsClosed (Set.range (curveCoordMap Γ f))) :
    congruenceVariety (RingCon.ker (curveEvalHom Γ f hf).toRingHom) =
      Set.range (curveCoordMap Γ f) := by
  rw [ker_curveEvalHom_eq_vanishingCon_range Γ f hf]
  exact Tropical.RatFunc.congruenceVariety_vanishingCon_of_isClosed hclosed

private lemma isClosedMap_curveCoordMap_of_surjective (Γ : TropicalCurve V BEdge Ray) {n : ℕ}
    (f : Fin n → Γ.RatFunc) (hf : ∀ i, f i ≠ 0)
    (hsurj : Function.Surjective (curveEvalHom Γ f hf)) :
    IsClosedMap (curveCoordMap Γ f) := by
  intro C hC
  rw [← closure_subset_iff_isClosed]
  intro a ha
  obtain ⟨u, huC, huta⟩ := mem_closure_iff_seq_limit.mp ha
  choose x hxC hxu using huC
  have hθx : Tendsto (fun k ↦ curveCoordMap Γ f (x k)) atTop (𝓝 a) := by
    simpa only [hxu] using huta
  let g : ℕ → Γ.ExtPoint := fun k ↦ .finite (x k)
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_clusterPt (f := Filter.map g atTop) (by simp)
  let F : Filter ℕ := atTop ⊓ Filter.comap g (𝓝 p)
  have hFne : F.NeBot := by
    rw [← Filter.map_neBot_iff g, show F = atTop ⊓ Filter.comap g (𝓝 p) from rfl,
      Filter.push_pull, inf_comm]
    exact hp
  have hFg : Tendsto g F (𝓝 p) := tendsto_comap.mono_left inf_le_right
  have hFθ : Tendsto (fun k ↦ curveCoordMap Γ f (x k)) F (𝓝 a) := hθx.mono_left inf_le_left
  cases p with
  | infty r =>
    obtain ⟨i, hi⟩ := remark_3_10 Γ f hf hsurj r
    have h1 : Tendsto (fun k ↦ (curveCoordMap Γ f (x k) i : EReal)) F
        (𝓝 ((f i).evalExt (.infty r))) := by
      have h := (TropicalCurve.RatFunc.continuous_evalExt (f i)).continuousAt.tendsto.comp hFg
      simpa only [Function.comp_def, g, evalExt_finite_eq_curveCoordMap Γ f hf] using h
    have h2 : Tendsto (fun k ↦ (curveCoordMap Γ f (x k) i : EReal)) F (𝓝 ((a i : ℝ) : EReal)) :=
      EReal.tendsto_coe.mpr ((continuous_apply i).continuousAt.tendsto.comp hFθ)
    have heq : (f i).evalExt (.infty r) = (a i : EReal) := tendsto_nhds_unique h1 h2
    rcases hi with htop | hbot
    · rw [htop] at heq; exact absurd heq (EReal.top_ne_coe _)
    · rw [hbot] at heq; exact absurd heq (EReal.bot_ne_coe _)
  | finite x₀ =>
    have hx_tend : Tendsto x F (𝓝 x₀) :=
      Γ.isOpenEmbedding_extPoint_finite.isInducing.tendsto_nhds_iff.mpr hFg
    have hx₀C : x₀ ∈ C := hC.mem_of_tendsto hx_tend (Eventually.of_forall hxC)
    have hθx₀ : Tendsto (fun k ↦ curveCoordMap Γ f (x k)) F (𝓝 (curveCoordMap Γ f x₀)) :=
      (prop_3_12_part3 Γ f hf).continuousAt.tendsto.comp hx_tend
    exact ⟨x₀, hx₀C, tendsto_nhds_unique hθx₀ hFθ⟩

private lemma rightSlope_chipFiringPoint_edge_Ico (Γ : TropicalCurve V BEdge Ray) (e : BEdge)
    {t₀ L : ℝ} (ht₀ : t₀ ∈ Set.Ico 0 (Γ.graph.edgeLen e)) (hL : 0 < L) :
    MetricGraph.rightSlopeOnIcc 0 (Γ.graph.edgeLen e)
      (fun s ↦ -min (dist (Γ.graph.edgeMap e t₀) (Γ.graph.edgeMap e s)) L) t₀ = -1 := by
  set ε := min L (Γ.graph.edgeLen e / 2)
  have hε : 0 < ε := lt_min hL (half_pos (Γ.graph.edgeLen_pos e))
  refine MetricGraph.rightSlopeOnIcc_eq_of_affine ht₀.1 ht₀.2 hε fun s hs ↦ ?_
  have hs_mem : s ∈ Set.Icc 0 (Γ.graph.edgeLen e) :=
    ⟨le_trans ht₀.1 hs.1, hs.2.trans (min_le_left _ _)⟩
  have hdiff : s - t₀ ≤ ε := by linarith [hs.2.trans (min_le_right _ _)]
  have habs : |s - t₀| = s - t₀ := abs_of_nonneg (sub_nonneg.mpr hs.1)
  have hdist : dist (Γ.graph.edgeMap e t₀) (Γ.graph.edgeMap e s) = s - t₀ := by
    rw [Γ.graph.dist_edgeMap_eq_abs_sub_of_le_half e ⟨ht₀.1, ht₀.2.le⟩ hs_mem
      (by rw [habs]; exact hdiff.trans (min_le_right _ _)), habs]
  rw [hdist, dist_self, min_eq_left hL.le, min_eq_left (hdiff.trans (min_le_left _ _))]
  ring

private lemma rightSlopeOnIci_max_mem {f g : ℝ → ℝ} (hf : MetricGraph.IsPiecewiseAffineOnIci f)
    (hg : MetricGraph.IsPiecewiseAffineOnIci g) {t : ℝ} (ht : 0 ≤ t) :
    MetricGraph.rightSlopeOnIci (fun s ↦ max (f s) (g s)) t = MetricGraph.rightSlopeOnIci f t ∨
      MetricGraph.rightSlopeOnIci (fun s ↦ max (f s) (g s)) t =
        MetricGraph.rightSlopeOnIci g t := by
  rw [MetricGraph.rightSlopeOnIci_def, MetricGraph.rightSlopeOnIci_def,
    MetricGraph.rightSlopeOnIci_def]
  have hlt : t < max 1 (t + 1) := lt_of_lt_of_le (lt_add_one t) (le_max_right 1 (t + 1))
  exact rightSlopeOnIcc_max_mem (hf.toIcc (max 1 (t + 1))) (hg.toIcc (max 1 (t + 1))) ht hlt

private lemma isPrimitiveIntVec_of_slope_functional (Γ : TropicalCurve V BEdge Ray) {n : ℕ}
    (f : Fin n → Γ.RatFunc) (hf : ∀ i, f i ≠ 0) (hgen : GeneratesRatFunc Γ f)
    (slope : (Γ.graph.Point → ℝ) → ℝ)
    (hconst : ∀ r : ℝ, slope (fun _ ↦ r) = 0)
    (hmax : ∀ {u v : Γ.graph.Point → ℝ}, Γ.graph.IsPiecewiseIntegralAffine u →
      Γ.graph.IsPiecewiseIntegralAffine v →
      slope (fun x ↦ max (u x) (v x)) = slope u ∨ slope (fun x ↦ max (u x) (v x)) = slope v)
    (hadd : ∀ {u v : Γ.graph.Point → ℝ}, Γ.graph.IsPiecewiseIntegralAffine u →
      Γ.graph.IsPiecewiseIntegralAffine v → slope (fun x ↦ u x + v x) = slope u + slope v)
    (hneg : ∀ {u : Γ.graph.Point → ℝ}, Γ.graph.IsPiecewiseIntegralAffine u →
      slope (fun x ↦ -u x) = -slope u)
    (w : Fin n → ℤ) (hw : ∀ i, slope (fun x ↦ curveCoordMap Γ f x i) = (w i : ℝ))
    (hunit : ∃ u : Γ.graph.Point → ℝ, Γ.graph.IsPiecewiseIntegralAffine u ∧ slope u = -1) :
    IsPrimitiveIntVec fun i ↦ slope (fun x ↦ curveCoordMap Γ f x i) := by
  rw [isPrimitiveIntVec_iff]
  refine ⟨w, hw, ?_⟩
  set d : ℕ := Finset.univ.gcd fun i : Fin n ↦ (w i).natAbs
  let S : Set Γ.RatFunc := {g | g = 0 ∨ ∃ (val : Γ.graph.Point → ℝ)
    (hPIA : Γ.graph.IsPiecewiseIntegralAffine val), g = .finite val hPIA ∧
    ∃ k : ℤ, (d : ℤ) ∣ k ∧ slope val = (k : ℝ)}
  have hall : ∀ g : Γ.RatFunc, g ∈ S := by
    refine hgen S ?_ ?_ ?_ ?_ ?_
    · intro c
      change TropicalCurve.RatFunc.ofScalarHom Γ c ∈ S
      rw [TropicalCurve.RatFunc.ofScalarHom_apply]
      cases MaxTropical.untrop c with
      | bot => exact Or.inl TropicalCurve.RatFunc.zero_eq_bot.symm
      | coe rc =>
        exact Or.inr ⟨fun _ ↦ rc, isPiecewiseIntegralAffine_const Γ.graph rc,
          TropicalCurve.RatFunc.const_def Γ rc, 0, dvd_zero _, by simpa using hconst rc⟩
    · intro i
      cases hfi : f i with
      | bot => exact absurd (hfi.trans TropicalCurve.RatFunc.zero_eq_bot.symm) (hf i)
      | finite val hPIA =>
        refine Or.inr ⟨val, hPIA, rfl, w i,
          Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ i)), ?_⟩
        have hfun : val = fun x ↦ curveCoordMap Γ f x i :=
          funext fun x ↦ (curveCoordMap_eq_val_of_finite Γ f hfi x).symm
        rw [hfun, hw i]
    · intro a ha b hb
      rcases ha with rfl | ⟨va, haPIA, rfl, ka, hka, hva⟩
      · simpa only [zero_add] using hb
      rcases hb with rfl | ⟨vb, hbPIA, rfl, kb, hkb, hvb⟩
      · rw [add_zero]; exact Or.inr ⟨va, haPIA, rfl, ka, hka, hva⟩
      refine Or.inr ⟨fun x ↦ max (va x) (vb x), isPiecewiseIntegralAffine_max haPIA hbPIA,
        TropicalCurve.RatFunc.finite_add_finite haPIA hbPIA, ?_⟩
      rcases hmax haPIA hbPIA with hL | hR
      · exact ⟨ka, hka, hL.trans hva⟩
      · exact ⟨kb, hkb, hR.trans hvb⟩
    · intro a ha b hb
      rcases ha with rfl | ⟨va, haPIA, rfl, ka, hka, hva⟩
      · exact Or.inl (zero_mul b)
      rcases hb with rfl | ⟨vb, hbPIA, rfl, kb, hkb, hvb⟩
      · exact Or.inl (mul_zero _)
      refine Or.inr ⟨fun x ↦ va x + vb x, haPIA.add hbPIA,
        TropicalCurve.RatFunc.finite_mul_finite haPIA hbPIA, ka + kb, dvd_add hka hkb, ?_⟩
      rw [hadd haPIA hbPIA, hva, hvb, Int.cast_add]
    · intro a ha
      rcases ha with rfl | ⟨va, haPIA, rfl, ka, hka, hva⟩
      · exact Or.inl inv_zero
      refine Or.inr ⟨fun x ↦ -va x, haPIA.neg, TropicalCurve.RatFunc.inv_finite haPIA,
        -ka, dvd_neg.mpr hka, ?_⟩
      rw [hneg haPIA, hva, Int.cast_neg]
  obtain ⟨u, hu, hsl⟩ := hunit
  rcases hall (.finite u hu) with h0 | ⟨val, hPIA, heq, k, hdk, hslope⟩
  · rw [TropicalCurve.RatFunc.zero_eq_bot] at h0
    cases h0
  · have huval : u = val := by cases heq; rfl
    rw [← huval, hsl] at hslope
    have hk : k = -1 := by exact_mod_cast hslope.symm
    subst hk
    exact Nat.eq_one_of_dvd_one (by simpa using Int.ofNat_dvd_left.mp hdk)

private lemma isLocalLatticeIsometry_of_surjective (Γ : TropicalCurve V BEdge Ray) {n : ℕ}
    (f : Fin n → Γ.RatFunc) (hf : ∀ i, f i ≠ 0)
    (hsurj : Function.Surjective (curveEvalHom Γ f hf)) :
    Γ.IsLocalLatticeIsometry (curveCoordMap Γ f) := by
  have hgen : GeneratesRatFunc Γ f :=
    (generatesRatFunc_iff_surjective_curveEvalHom Γ f hf).mpr hsurj
  have hPIA_coord : ∀ i : Fin n,
      Γ.graph.IsPiecewiseIntegralAffine (fun x ↦ curveCoordMap Γ f x i) := by
    intro i
    cases hfi : f i with
    | bot => exact absurd (hfi.trans TropicalCurve.RatFunc.zero_eq_bot.symm) (hf i)
    | finite val hPIA =>
      have hfun : (fun x ↦ curveCoordMap Γ f x i) = val :=
        funext fun x ↦ curveCoordMap_eq_val_of_finite Γ f hfi x
      rw [hfun]
      exact hPIA
  rw [TropicalCurve.isLocalLatticeIsometry_iff]
  refine ⟨fun i ↦ (hPIA_coord i).isPiecewiseAffine, fun e t ht ↦ ?_, fun r t ht ↦ ?_⟩
  · choose w hw using fun i ↦ (hPIA_coord i).2.1 e t ht
    refine isPrimitiveIntVec_of_slope_functional Γ f hf hgen
      (fun u ↦ MetricGraph.rightSlopeOnIcc 0 (Γ.graph.edgeLen e)
        (fun s ↦ u (Γ.graph.edgeMap e s)) t)
      (fun rc ↦ MetricGraph.rightSlopeOnIcc_const rc ht.1 ht.2)
      (fun hu hv ↦ rightSlopeOnIcc_max_mem (hu.isPiecewiseAffine.1 e)
        (hv.isPiecewiseAffine.1 e) ht.1 ht.2)
      (fun hu hv ↦ MetricGraph.rightSlopeOnIcc_add (hu.isPiecewiseAffine.1 e)
        (hv.isPiecewiseAffine.1 e) ht.1 ht.2)
      (fun {u} hu ↦ by
        have h : (fun s ↦ -u (Γ.graph.edgeMap e s)) =
            fun s ↦ (-1 : ℝ) * u (Γ.graph.edgeMap e s) := funext fun s ↦ by ring
        rw [h, MetricGraph.rightSlopeOnIcc_smul (-1) (hu.isPiecewiseAffine.1 e) ht.1 ht.2]; ring)
      w (fun i ↦ (hw i).symm) ⟨fun x ↦ -min (dist (Γ.graph.edgeMap e t) x) 1,
        (isPiecewiseIntegralAffine_min (Γ.isPiecewiseIntegralAffine_dist _)
          (isPiecewiseIntegralAffine_const Γ.graph 1)).neg,
        rightSlope_chipFiringPoint_edge_Ico Γ e ht zero_lt_one⟩
  · choose w hw using fun i ↦ (hPIA_coord i).2.2 r t ht
    refine isPrimitiveIntVec_of_slope_functional Γ f hf hgen
      (fun u ↦ MetricGraph.rightSlopeOnIci (fun s ↦ u (Γ.graph.rayMap r s)) t)
      (fun rc ↦ MetricGraph.rightSlopeOnIci_const rc ht)
      (fun hu hv ↦ rightSlopeOnIci_max_mem (hu.isPiecewiseAffine.2 r)
        (hv.isPiecewiseAffine.2 r) ht)
      (fun hu hv ↦ MetricGraph.rightSlopeOnIci_add (hu.isPiecewiseAffine.2 r)
        (hv.isPiecewiseAffine.2 r) ht)
      (fun {u} hu ↦ by
        have h : (fun s ↦ -u (Γ.graph.rayMap r s)) =
            fun s ↦ (-1 : ℝ) * u (Γ.graph.rayMap r s) := funext fun s ↦ by ring
        rw [h, MetricGraph.rightSlopeOnIci_smul (-1) (hu.isPiecewiseAffine.2 r) ht]; ring)
      w (fun i ↦ (hw i).symm) ⟨fun x ↦ -min (dist (Γ.graph.rayMap r t) x) 1,
        (isPiecewiseIntegralAffine_min (Γ.isPiecewiseIntegralAffine_dist _)
          (isPiecewiseIntegralAffine_const Γ.graph 1)).neg,
        TropicalCurve.rightSlope_chipFiringPoint_ray Γ r ht zero_lt_one⟩

/-- **Proposition 3.12, part (5)** (`prop2`, `main.tex:466`): if `ψ` is surjective, then
`V ⊆ Set.range θ` (hence `Set.range θ = V`), `θ` is injective, `θ` is a local lattice isometry,
`Set.range θ` is closed, and `θ` is a closed embedding. -/
theorem prop_3_12_part5 (Γ : TropicalCurve V BEdge Ray) {n : ℕ}
    (f : Fin n → Γ.RatFunc) (hf : ∀ i, f i ≠ 0)
    (hsurj : Function.Surjective (curveEvalHom Γ f hf)) :
    congruenceVariety (RingCon.ker (curveEvalHom Γ f hf).toRingHom) ⊆
        Set.range (curveCoordMap Γ f) ∧
      Function.Injective (curveCoordMap Γ f) ∧
      Γ.IsLocalLatticeIsometry (curveCoordMap Γ f) ∧
      IsClosed (Set.range (curveCoordMap Γ f)) ∧
      Topology.IsClosedEmbedding (curveCoordMap Γ f) := by
  have hinj : Function.Injective (curveCoordMap Γ f) := by
    intro x y hxy
    obtain ⟨g, hg⟩ := hsurj (Γ.chipFiringPointInf x)
    have h1 : TropicalCurve.RatFunc.evalFinite y (Γ.chipFiringPointInf x) = 1 := by
      rw [← hg, prop_3_12_part1 Γ f hf g y, ← hxy, ← prop_3_12_part1 Γ f hf g x, hg,
        TropicalCurve.chipFiringPointInf_evalFinite_self]
    exact ((TropicalCurve.chipFiringPointInf_evalFinite_eq_one_iff Γ x y).mp h1).symm
  have hcm : IsClosedMap (curveCoordMap Γ f) :=
    isClosedMap_curveCoordMap_of_surjective Γ f hf hsurj
  have hclosed : IsClosed (Set.range (curveCoordMap Γ f)) := by
    rw [← Set.image_univ]
    exact hcm Set.univ isClosed_univ
  have hsub : congruenceVariety (RingCon.ker (curveEvalHom Γ f hf).toRingHom) ⊆
      Set.range (curveCoordMap Γ f) :=
    (congruenceVariety_ker_eq_range_of_isClosed Γ f hf hclosed).subset
  have hce : Topology.IsClosedEmbedding (curveCoordMap Γ f) :=
    Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      (prop_3_12_part3 Γ f hf) hinj hcm
  exact ⟨hsub, hinj, isLocalLatticeIsometry_of_surjective Γ f hf hsurj, hclosed, hce⟩

/-- **Proposition 3.12** (`prop2`, `main.tex:454-522`): combined statement bundling parts (1)–(5)
for the induced homomorphism `ψ = curveEvalHom Γ f hf` and coordinate map `θ = curveCoordMap Γ f`.
-/
theorem prop_3_12 (Γ : TropicalCurve V BEdge Ray) {n : ℕ}
    (f : Fin n → Γ.RatFunc) (hf : ∀ i, f i ≠ 0) :
    (∀ (g : TropRatFunc n) (x : Γ.graph.Point),
      TropicalCurve.RatFunc.evalFinite x (curveEvalHom Γ f hf g) =
        Tropical.RatFunc.evalReal (curveCoordMap Γ f x) g) ∧
    Set.range (curveCoordMap Γ f) ⊆
      congruenceVariety (RingCon.ker (curveEvalHom Γ f hf).toRingHom) ∧
    Continuous (curveCoordMap Γ f) ∧
    RingCon.ker (curveEvalHom Γ f hf).toRingHom =
      vanishingCon (congruenceVariety (RingCon.ker (curveEvalHom Γ f hf).toRingHom)) ∧
    (Function.Surjective (curveEvalHom Γ f hf) →
      congruenceVariety (RingCon.ker (curveEvalHom Γ f hf).toRingHom) ⊆
          Set.range (curveCoordMap Γ f) ∧
        Function.Injective (curveCoordMap Γ f) ∧
        Γ.IsLocalLatticeIsometry (curveCoordMap Γ f) ∧
        IsClosed (Set.range (curveCoordMap Γ f)) ∧
        Topology.IsClosedEmbedding (curveCoordMap Γ f)) :=
  ⟨prop_3_12_part1 Γ f hf, prop_3_12_part2 Γ f hf, prop_3_12_part3 Γ f hf,
    prop_3_12_part4 Γ f hf, prop_3_12_part5 Γ f hf⟩

/-! ### Corollary 3.13 (`main.tex:524-531`) -/

private lemma mem_ball_pi_iff {n : ℕ} {x a : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ) :
    x ∈ Metric.ball a δ ↔ ∀ i : Fin n, |x i - a i| < δ := by
  rw [Metric.mem_ball, dist_pi_lt_iff hδ]
  simp only [Real.dist_eq]

private lemma isPreconnected_segment_in {n : ℕ} {B : Set (Fin n → ℝ)} {y z : Fin n → ℝ}
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i ↦ (1 - t) * y i + t * z i) ∈ B) :
    ∃ S : Set (Fin n → ℝ), IsPreconnected S ∧ S ⊆ B ∧ y ∈ S ∧ z ∈ S := by
  let γ : ℝ → Fin n → ℝ := fun t i ↦ (1 - t) * y i + t * z i
  have hcont : Continuous γ := continuous_pi fun i ↦ by fun_prop
  refine ⟨γ '' Set.Icc (0 : ℝ) 1, isPreconnected_Icc.image γ hcont.continuousOn,
    fun _ ⟨t, ht, h⟩ ↦ h ▸ hseg t ht,
    ⟨0, ⟨le_rfl, zero_le_one⟩, by ext i; simp [γ]⟩,
    ⟨1, ⟨zero_le_one, le_rfl⟩, by ext i; simp [γ]⟩⟩

private lemma isConnected_ball_diff_singleton_pi {n : ℕ} (hn : 2 ≤ n)
    (a : Fin n → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IsConnected (Metric.ball a δ \ {a}) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
  let p₀ : Fin n → ℝ := fun i ↦ if i = i₀ then a i₀ + δ / 2 else a i
  have hp₀B : p₀ ∈ Metric.ball a δ := (mem_ball_pi_iff hδ).mpr fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; simp only [p₀, ↓reduceIte, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith
    · simp only [p₀, hi, ↓reduceIte, sub_self, abs_zero]; exact hδ
  have hp₀_mem : p₀ ∈ Metric.ball a δ \ {a} := ⟨hp₀B, fun h ↦ by
    have := congrFun h i₀; simp only [p₀, ↓reduceIte] at this; linarith⟩
  have hconv : ∀ (u v : Fin n → ℝ), u ∈ Metric.ball a δ → v ∈ Metric.ball a δ →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, (fun i ↦ (1 - t) * u i + t * v i) ∈ Metric.ball a δ := by
    intro u v hu hv t ht
    rw [mem_ball_pi_iff hδ] at hu hv ⊢
    intro i
    calc |(1 - t) * u i + t * v i - a i|
        = |(1 - t) * (u i - a i) + t * (v i - a i)| := by congr 1; ring
      _ ≤ |(1 - t) * (u i - a i)| + |t * (v i - a i)| := abs_add_le _ _
      _ = (1 - t) * |u i - a i| + t * |v i - a i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
      _ < (1 - t) * δ + t * δ := by
          by_cases ht0 : t = 0
          · subst ht0; simpa using hu i
          · by_cases ht1 : t = 1
            · subst ht1; simpa using hv i
            · exact add_lt_add
                (mul_lt_mul_of_pos_left (hu i) (sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)))
                (mul_lt_mul_of_pos_left (hv i) (lt_of_le_of_ne ht.1 (Ne.symm ht0)))
      _ = δ := by ring
  have hjoin : ∀ y ∈ Metric.ball a δ \ {a},
      ∃ S, IsPreconnected S ∧ S ⊆ Metric.ball a δ \ {a} ∧ y ∈ S ∧ p₀ ∈ S := by
    have hcase1 : ∀ w ∈ Metric.ball a δ \ {a}, (∃ j : Fin n, j ≠ i₀ ∧ w j ≠ a j) →
        ∃ S, IsPreconnected S ∧ S ⊆ Metric.ball a δ \ {a} ∧ w ∈ S ∧ p₀ ∈ S := by
      rintro w ⟨hwB, _⟩ ⟨j, hji₀, hwj⟩
      let m : Fin n → ℝ := fun i ↦ if i = i₀ then a i₀ + δ / 2 else w i
      have hmB : m ∈ Metric.ball a δ := (mem_ball_pi_iff hδ).mpr fun i ↦ by
        by_cases hi : i = i₀
        · subst hi; simp only [m, ↓reduceIte, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
          linarith
        · simp only [m, hi, ↓reduceIte]; exact (mem_ball_pi_iff hδ).mp hwB i
      obtain ⟨S₁, hS₁_pc, hS₁_sub, hwS₁, hmS₁⟩ := isPreconnected_segment_in
        (B := Metric.ball a δ \ {a}) (y := w) (z := m) fun t ht ↦
          ⟨hconv w m hwB hmB t ht, fun heq ↦ by
            have hj := congrFun heq j; simp only [m, hji₀, ↓reduceIte] at hj
            exact hwj (by linarith)⟩
      obtain ⟨S₂, hS₂_pc, hS₂_sub, hmS₂, hp₀S₂⟩ := isPreconnected_segment_in
        (B := Metric.ball a δ \ {a}) (y := m) (z := p₀) fun t ht ↦
          ⟨hconv m p₀ hmB hp₀B t ht, fun heq ↦ by
            have hi := congrFun heq i₀; simp only [m, p₀, ↓reduceIte] at hi; linarith⟩
      exact ⟨S₁ ∪ S₂, hS₁_pc.union m hmS₁ hmS₂ hS₂_pc, Set.union_subset hS₁_sub hS₂_sub,
        Or.inl hwS₁, Or.inr hp₀S₂⟩
    intro y hy
    by_cases hj : ∃ j : Fin n, j ≠ i₀ ∧ y j ≠ a j
    · exact hcase1 y hy hj
    · push Not at hj
      have hyi₀ : y i₀ ≠ a i₀ := fun h0 ↦ hy.2 <| funext fun i ↦
        if hi : i = i₀ then hi ▸ h0 else hj i hi
      let w : Fin n → ℝ := fun i ↦ if i = i₁ then a i₁ + δ / 2 else y i
      have hwB : w ∈ Metric.ball a δ := (mem_ball_pi_iff hδ).mpr fun i ↦ by
        by_cases hi : i = i₁
        · subst hi; simp only [w, ↓reduceIte, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
          linarith
        · simp only [w, hi, ↓reduceIte]; exact (mem_ball_pi_iff hδ).mp hy.1 i
      have hw_ne : w ≠ a := fun heq ↦ by
        have := congrFun heq i₁; simp only [w, ↓reduceIte] at this; linarith
      obtain ⟨S₀, hS₀_pc, hS₀_sub, hyS₀, hwS₀⟩ := isPreconnected_segment_in
        (B := Metric.ball a δ \ {a}) (y := y) (z := w) fun t ht ↦
          ⟨hconv y w hy.1 hwB t ht, fun heq ↦ by
            have hi := congrFun heq i₀; simp only [w, hi₀₁, ↓reduceIte] at hi
            exact hyi₀ (by linarith)⟩
      obtain ⟨S₁, hS₁_pc, hS₁_sub, hwS₁, hp₀S₁⟩ :=
        hcase1 w ⟨hwB, hw_ne⟩ ⟨i₁, hi₀₁.symm, by simp [w]; linarith⟩
      exact ⟨S₀ ∪ S₁, hS₀_pc.union w hwS₀ hwS₁ hS₁_pc, Set.union_subset hS₀_sub hS₁_sub,
        Or.inl hyS₀, Or.inr hp₀S₁⟩
  refine ⟨⟨p₀, hp₀_mem⟩, fun U V hU hV hsub ⟨y₁, hy₁B, hy₁U⟩ ⟨y₂, hy₂B, hy₂V⟩ ↦ ?_⟩
  obtain ⟨S₁, hS₁_pc, hS₁_sub, hy₁S₁, hp₀S₁⟩ := hjoin y₁ hy₁B
  obtain ⟨S₂, hS₂_pc, hS₂_sub, hy₂S₂, hp₀S₂⟩ := hjoin y₂ hy₂B
  have hU12 := (hS₁_pc.union p₀ hp₀S₁ hp₀S₂ hS₂_pc) U V hU hV
    ((Set.union_subset hS₁_sub hS₂_sub).trans hsub) ⟨y₁, Or.inl hy₁S₁, hy₁U⟩
    ⟨y₂, Or.inr hy₂S₂, hy₂V⟩
  exact hU12.mono (Set.inter_subset_inter_left _ (Set.union_subset hS₁_sub hS₂_sub))

private lemma false_of_homeomorph_open_split {n : ℕ} (hn : 2 ≤ n)
    (Γ : TropicalCurve V BEdge Ray) (hθ : Γ.graph.Point ≃ₜ (Fin n → ℝ))
    {U UL UR : Set Γ.graph.Point} {x₀ : Γ.graph.Point}
    (hU : IsOpen U) (hx₀U : x₀ ∈ U) (hUL : IsOpen UL) (hUR : IsOpen UR)
    (hx₀L : x₀ ∉ UL) (hx₀R : x₀ ∉ UR)
    (hdisj : Disjoint UL UR) (hsplit : U \ {x₀} ⊆ UL ∪ UR)
    {γ : ℝ → Γ.graph.Point} {t₀ : ℝ} (hγ_cont : Continuous γ) (hγt₀ : γ t₀ = x₀)
    (hγ_sides : ∃ η₀ > 0, ∀ ε, 0 < ε → ε < η₀ → γ (t₀ - ε) ∈ UL ∧ γ (t₀ + ε) ∈ UR) :
    False := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hθ.isOpenMap _ hU) (hθ x₀) ⟨x₀, hx₀U, rfl⟩
  let S : Set Γ.graph.Point := hθ.symm '' (Metric.ball (hθ x₀) δ \ {hθ x₀})
  have hSconn : IsConnected S :=
    (isConnected_ball_diff_singleton_pi hn (hθ x₀) hδ).image hθ.symm
      hθ.symm.continuous.continuousOn
  have hSsub : S ⊆ UL ∪ UR := by
    rintro x ⟨y, ⟨hyB, hyne⟩, rfl⟩
    obtain ⟨z, hzU, hzy⟩ := hball hyB
    have hzx : hθ.symm y = z := by rw [← hzy, Homeomorph.symm_apply_apply]
    refine hsplit ⟨hzx ▸ hzU, fun hxeq ↦ hyne ?_⟩
    rw [← hzy, ← hzx, Set.mem_singleton_iff.mp hxeq]
    rfl
  have hnhds : hθ.symm '' Metric.ball (hθ x₀) δ ∈ 𝓝 x₀ :=
    (hθ.symm.isOpenMap _ Metric.isOpen_ball).mem_nhds
      ⟨hθ x₀, Metric.mem_ball_self hδ, hθ.symm_apply_apply x₀⟩
  have hcont_at : ContinuousAt γ t₀ := hγ_cont.continuousAt
  rw [ContinuousAt, hγt₀] at hcont_at
  obtain ⟨η₁, hη₁, hη₁_ball⟩ := Metric.mem_nhds_iff.mp (hcont_at hnhds)
  obtain ⟨η₀, hη₀, hsides⟩ := hγ_sides
  let ε : ℝ := min (η₀ / 2) (η₁ / 2)
  have hε : 0 < ε := lt_min (half_pos hη₀) (half_pos hη₁)
  have hε₀ : ε < η₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη₀)
  have hε₁ : ε < η₁ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη₁)
  have hmemS : ∀ {s : ℝ}, |s - t₀| < η₁ → γ s ≠ x₀ → γ s ∈ S := by
    intro s hs hne
    obtain ⟨y, hyB, hy_eq⟩ := hη₁_ball (by rw [Metric.mem_ball, Real.dist_eq]; exact hs)
    exact ⟨y, ⟨hyB, fun hya ↦ hne (hy_eq ▸ hya ▸ hθ.symm_apply_apply x₀)⟩, hy_eq⟩
  obtain ⟨hL, hR⟩ := hsides ε hε hε₀
  have hL_in : γ (t₀ - ε) ∈ S ∩ UL :=
    ⟨hmemS (by rw [show t₀ - ε - t₀ = -ε by ring, abs_neg, abs_of_pos hε]; exact hε₁)
      (fun heq ↦ hx₀L (heq ▸ hL)), hL⟩
  have hR_in : γ (t₀ + ε) ∈ S ∩ UR :=
    ⟨hmemS (by rw [show t₀ + ε - t₀ = ε by ring, abs_of_pos hε]; exact hε₁)
      (fun heq ↦ hx₀R (heq ▸ hR)), hR⟩
  obtain ⟨z, -, hzL, hzR⟩ := hSconn.isPreconnected UL UR hUL hUR hSsub ⟨_, hL_in⟩ ⟨_, hR_in⟩
  exact Set.disjoint_left.mp hdisj hzL hzR

private lemma isOpen_edge_half_left (Γ : TropicalCurve V BEdge Ray) (e : BEdge) (t₀ : ℝ) :
    IsOpen {x : Γ.graph.Point |
      ∃ s : Set.Ioo (0 : ℝ) (Γ.graph.edgeLen e), x = .edge e s ∧ s.1 < t₀} := by
  rw [Metric.isOpen_iff]
  rintro x ⟨s, rfl, hst₀⟩
  let r : ℝ := min (min s.1 (Γ.graph.edgeLen e - s.1)) (t₀ - s.1)
  have hr : 0 < r := lt_min (lt_min s.2.1 (sub_pos.mpr s.2.2)) (sub_pos.mpr hst₀)
  refine ⟨r, hr, fun y hy ↦ ?_⟩
  rw [Metric.mem_ball, dist_comm] at hy
  have hyU : y ∈ Γ.graph.openEdgeSet e := by
    by_contra hnot
    linarith [Γ.graph.min_le_dist_edge_of_notMem_openEdgeSet e s hnot,
      min_le_left (min s.1 (Γ.graph.edgeLen e - s.1)) (t₀ - s.1)]
  rcases hyU with ⟨s', rfl⟩
  refine ⟨s', rfl, ?_⟩
  have hdist : dist (Γ.graph.edgeMap e s.1) (Γ.graph.edgeMap e s'.1) < r := by
    have h1 : Γ.graph.edgeMap e s.1 = .edge e s := by
      simp [MetricGraph.edgeMap_def, not_le.mpr s.2.1, not_le.mpr s.2.2]
    have h2 : Γ.graph.edgeMap e s'.1 = .edge e s' := by
      simp [MetricGraph.edgeMap_def, not_le.mpr s'.2.1, not_le.mpr s'.2.2]
    rwa [h1, h2]
  have hlt := lt_of_le_of_lt
    (Γ.graph.min_abs_sub_le_dist_edgeMap e ⟨s.2.1.le, s.2.2.le⟩ ⟨s'.2.1.le, s'.2.2.le⟩) hdist
  have hnot_right : ¬ (Γ.graph.edgeLen e - |s'.1 - s.1| < r) := by
    have hr1 : r ≤ s.1 := (min_le_left _ _).trans (min_le_left _ _)
    have hr2 : r ≤ Γ.graph.edgeLen e - s.1 := (min_le_left _ _).trans (min_le_right _ _)
    rcases le_total s.1 s'.1 with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith [s'.2.2]
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)]; linarith [s'.2.1]
  linarith [(abs_lt.mp ((min_lt_iff.mp hlt).resolve_right hnot_right)).2,
    min_le_right (min s.1 (Γ.graph.edgeLen e - s.1)) (t₀ - s.1)]

private lemma isOpen_edge_half_right (Γ : TropicalCurve V BEdge Ray) (e : BEdge) (t₀ : ℝ) :
    IsOpen {x : Γ.graph.Point |
      ∃ s : Set.Ioo (0 : ℝ) (Γ.graph.edgeLen e), x = .edge e s ∧ t₀ < s.1} := by
  rw [Metric.isOpen_iff]
  rintro x ⟨s, rfl, hst₀⟩
  let r : ℝ := min (min s.1 (Γ.graph.edgeLen e - s.1)) (s.1 - t₀)
  have hr : 0 < r := lt_min (lt_min s.2.1 (sub_pos.mpr s.2.2)) (sub_pos.mpr hst₀)
  refine ⟨r, hr, fun y hy ↦ ?_⟩
  rw [Metric.mem_ball, dist_comm] at hy
  have hyU : y ∈ Γ.graph.openEdgeSet e := by
    by_contra hnot
    linarith [Γ.graph.min_le_dist_edge_of_notMem_openEdgeSet e s hnot,
      min_le_left (min s.1 (Γ.graph.edgeLen e - s.1)) (s.1 - t₀)]
  rcases hyU with ⟨s', rfl⟩
  refine ⟨s', rfl, ?_⟩
  have hdist : dist (Γ.graph.edgeMap e s.1) (Γ.graph.edgeMap e s'.1) < r := by
    have h1 : Γ.graph.edgeMap e s.1 = .edge e s := by
      simp [MetricGraph.edgeMap_def, not_le.mpr s.2.1, not_le.mpr s.2.2]
    have h2 : Γ.graph.edgeMap e s'.1 = .edge e s' := by
      simp [MetricGraph.edgeMap_def, not_le.mpr s'.2.1, not_le.mpr s'.2.2]
    rwa [h1, h2]
  have hlt := lt_of_le_of_lt
    (Γ.graph.min_abs_sub_le_dist_edgeMap e ⟨s.2.1.le, s.2.2.le⟩ ⟨s'.2.1.le, s'.2.2.le⟩) hdist
  have hnot_right : ¬ (Γ.graph.edgeLen e - |s'.1 - s.1| < r) := by
    have hr1 : r ≤ s.1 := (min_le_left _ _).trans (min_le_left _ _)
    have hr2 : r ≤ Γ.graph.edgeLen e - s.1 := (min_le_left _ _).trans (min_le_right _ _)
    rcases le_total s.1 s'.1 with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith [s'.2.2]
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)]; linarith [s'.2.1]
  linarith [(abs_lt.mp ((min_lt_iff.mp hlt).resolve_right hnot_right)).1,
    min_le_right (min s.1 (Γ.graph.edgeLen e - s.1)) (s.1 - t₀)]

private lemma isOpen_ray_half_left (Γ : TropicalCurve V BEdge Ray) (r : Ray) :
    IsOpen {x : Γ.graph.Point | ∃ s : Set.Ioi (0 : ℝ), x = .ray r s ∧ s.1 < 1} := by
  rw [Metric.isOpen_iff]
  rintro x ⟨s, rfl, hs1⟩
  let ρ : ℝ := min s.1 (1 - s.1)
  have hρ : 0 < ρ := lt_min s.2 (sub_pos.mpr hs1)
  refine ⟨ρ, hρ, fun y hy ↦ ?_⟩
  rw [Metric.mem_ball, dist_comm] at hy
  have hyU : y ∈ Γ.graph.openRaySet r := by
    by_contra hnot
    linarith [Γ.graph.le_dist_ray_of_notMem_openRaySet r s hnot, min_le_left s.1 (1 - s.1)]
  rcases hyU with ⟨s', rfl⟩
  refine ⟨s', rfl, ?_⟩
  have hdist : |s'.1 - s.1| < ρ := by
    have h1 : Γ.graph.rayMap r s.1 = .ray r s := by
      simp [MetricGraph.rayMap_def, not_le.mpr s.2]
    have h2 : Γ.graph.rayMap r s'.1 = .ray r s' := by
      simp [MetricGraph.rayMap_def, not_le.mpr s'.2]
    rw [← Γ.graph.dist_rayMap_eq_abs_sub r s.2.le s'.2.le, h1, h2]
    exact hy
  linarith [(abs_lt.mp hdist).2, min_le_right s.1 (1 - s.1)]

private lemma isOpen_ray_half_right (Γ : TropicalCurve V BEdge Ray) (r : Ray) :
    IsOpen {x : Γ.graph.Point | ∃ s : Set.Ioi (0 : ℝ), x = .ray r s ∧ 1 < s.1} := by
  rw [Metric.isOpen_iff]
  rintro x ⟨s, rfl, hs1⟩
  let ρ : ℝ := min s.1 (s.1 - 1)
  have hρ : 0 < ρ := lt_min s.2 (sub_pos.mpr hs1)
  refine ⟨ρ, hρ, fun y hy ↦ ?_⟩
  rw [Metric.mem_ball, dist_comm] at hy
  have hyU : y ∈ Γ.graph.openRaySet r := by
    by_contra hnot
    linarith [Γ.graph.le_dist_ray_of_notMem_openRaySet r s hnot, min_le_left s.1 (s.1 - 1)]
  rcases hyU with ⟨s', rfl⟩
  refine ⟨s', rfl, ?_⟩
  have hdist : |s'.1 - s.1| < ρ := by
    have h1 : Γ.graph.rayMap r s.1 = .ray r s := by
      simp [MetricGraph.rayMap_def, not_le.mpr s.2]
    have h2 : Γ.graph.rayMap r s'.1 = .ray r s' := by
      simp [MetricGraph.rayMap_def, not_le.mpr s'.2]
    rw [← Γ.graph.dist_rayMap_eq_abs_sub r s.2.le s'.2.le, h1, h2]
    exact hy
  linarith [(abs_lt.mp hdist).1, min_le_right s.1 (s.1 - 1)]

/-- **Corollary 3.13** (`main.tex:524-531`): for every `n ≥ 2` and every tropical curve `Γ`,
the tropical rational function semifield `TropRatFunc n` is not isomorphic to `Γ.RatFunc` as a
`Trop`-algebra. -/
theorem cor_3_13 {n : ℕ} (hn : 2 ≤ n) (Γ : TropicalCurve V BEdge Ray) :
    IsEmpty (TropRatFunc n ≃ₐ[Trop] Γ.RatFunc) := by
  refine ⟨fun e ↦ ?_⟩
  let f : Fin n → Γ.RatFunc := fun i ↦ e (Tropical.RatFunc.X i)
  have hf : ∀ i, f i ≠ 0 := fun i h0 ↦ by
    have hX : Tropical.RatFunc.X i = 0 := e.injective (h0.trans (map_zero e).symm)
    have hev := congrArg (Tropical.RatFunc.evalReal (fun _ : Fin n ↦ (0 : ℝ))) hX
    rw [Tropical.RatFunc.evalReal_X, map_zero] at hev
    exact trop_coe_ne_zero 0 hev
  have hψeq : curveEvalHom Γ f hf = e.toAlgHom :=
    (curveEvalHom_unique Γ f hf fun i ↦ rfl).symm
  have hsurj : Function.Surjective (curveEvalHom Γ f hf) := by rw [hψeq]; exact e.surjective
  have hinjψ : Function.Injective (curveEvalHom Γ f hf) := by rw [hψeq]; exact e.injective
  have hker : RingCon.ker (curveEvalHom Γ f hf).toRingHom = ⊥ := by
    ext g₁ g₂
    exact ⟨fun h ↦ hinjψ h, fun h ↦ by change g₁ = g₂ at h; rw [h]; rfl⟩
  have hV : congruenceVariety (RingCon.ker (curveEvalHom Γ f hf).toRingHom) = Set.univ := by
    rw [hker]; exact (prop_3_8_part1 n).1
  obtain ⟨hVsub, -, -, -, hceθ⟩ := prop_3_12_part5 Γ f hf hsurj
  have hsurjθ : Function.Surjective (curveCoordMap Γ f) := by
    rw [← Set.range_eq_univ]
    exact Set.eq_univ_of_univ_subset (hV ▸ hVsub)
  let hθ : Γ.graph.Point ≃ₜ (Fin n → ℝ) :=
    hceθ.toIsEmbedding.toHomeomorphOfSurjective hsurjθ
  by_cases hE : Nonempty BEdge
  · obtain ⟨eb⟩ := hE
    set t₀ : ℝ := Γ.graph.edgeLen eb / 2
    have ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) (Γ.graph.edgeLen eb) :=
      ⟨half_pos (Γ.graph.edgeLen_pos eb), half_lt_self (Γ.graph.edgeLen_pos eb)⟩
    refine false_of_homeomorph_open_split hn Γ hθ (t₀ := t₀)
      (Γ.graph.isOpen_openEdgeSet eb) ⟨⟨t₀, ht₀⟩, rfl⟩
      (isOpen_edge_half_left Γ eb t₀) (isOpen_edge_half_right Γ eb t₀)
      (fun ⟨s, hx, hs⟩ ↦ by
        have := congrArg Subtype.val (eq_of_heq (MetricGraph.Point.edge.inj hx).2)
        linarith)
      (fun ⟨s, hx, hs⟩ ↦ by
        have := congrArg Subtype.val (eq_of_heq (MetricGraph.Point.edge.inj hx).2)
        linarith)
      (Set.disjoint_left.mpr fun x ⟨s₁, hx₁, h₁⟩ ⟨s₂, hx₂, h₂⟩ ↦ by
        have := congrArg Subtype.val (eq_of_heq (MetricGraph.Point.edge.inj (hx₁.symm.trans hx₂)).2)
        linarith)
      (by
        rintro x ⟨⟨s, rfl⟩, hne⟩
        have hsne : s.1 ≠ t₀ := fun h ↦ hne (congrArg _ (Subtype.ext h))
        rcases lt_or_gt_of_ne hsne with hlt | hgt
        · exact Or.inl ⟨s, rfl, hlt⟩
        · exact Or.inr ⟨s, rfl, hgt⟩)
      (Γ.graph.continuous_edgeMap eb)
      (by simp [MetricGraph.edgeMap_def, not_le.mpr ht₀.1, not_le.mpr ht₀.2])
      ⟨t₀, ht₀.1, fun ε hε hεt₀ ↦ ?_⟩
    have hL : t₀ - ε ∈ Set.Ioo (0 : ℝ) (Γ.graph.edgeLen eb) := ⟨by linarith, by linarith [ht₀.2]⟩
    have hR : t₀ + ε ∈ Set.Ioo (0 : ℝ) (Γ.graph.edgeLen eb) :=
      ⟨by linarith [ht₀.1], by linarith [show 2 * t₀ = Γ.graph.edgeLen eb by ring]⟩
    exact ⟨⟨⟨t₀ - ε, hL⟩, by simp [MetricGraph.edgeMap_def, not_le.mpr hL.1, not_le.mpr hL.2],
        by linarith⟩,
      ⟨⟨t₀ + ε, hR⟩, by simp [MetricGraph.edgeMap_def, not_le.mpr hR.1, not_le.mpr hR.2],
        by linarith⟩⟩
  · by_cases hR : Nonempty Ray
    · obtain ⟨rb⟩ := hR
      refine false_of_homeomorph_open_split hn Γ hθ (t₀ := 1)
        (Γ.graph.isOpen_openRaySet rb) ⟨⟨1, zero_lt_one⟩, rfl⟩
        (isOpen_ray_half_left Γ rb) (isOpen_ray_half_right Γ rb)
        (fun ⟨s, hx, hs⟩ ↦ by
          have := congrArg Subtype.val (MetricGraph.Point.ray.inj hx).2
          linarith)
        (fun ⟨s, hx, hs⟩ ↦ by
          have := congrArg Subtype.val (MetricGraph.Point.ray.inj hx).2
          linarith)
        (Set.disjoint_left.mpr fun x ⟨s₁, hx₁, h₁⟩ ⟨s₂, hx₂, h₂⟩ ↦ by
          have := congrArg Subtype.val (MetricGraph.Point.ray.inj (hx₁.symm.trans hx₂)).2
          linarith)
        (by
          rintro x ⟨⟨s, rfl⟩, hne⟩
          have hsne : s.1 ≠ 1 := fun h ↦ hne (congrArg _ (Subtype.ext h))
          rcases lt_or_gt_of_ne hsne with hlt | hgt
          · exact Or.inl ⟨s, rfl, hlt⟩
          · exact Or.inr ⟨s, rfl, hgt⟩)
        (Γ.graph.continuous_rayMap rb)
        (by simp [MetricGraph.rayMap_def, not_le.mpr zero_lt_one])
        ⟨1, zero_lt_one, fun ε hε hε1 ↦ ?_⟩
      have hposL : (0 : ℝ) < 1 - ε := by linarith
      have hposR : (0 : ℝ) < 1 + ε := by linarith
      exact ⟨⟨⟨1 - ε, hposL⟩, by simp [MetricGraph.rayMap_def, not_le.mpr hposL], by linarith⟩,
        ⟨⟨1 + ε, hposR⟩, by simp [MetricGraph.rayMap_def, not_le.mpr hposR], by linarith⟩⟩
    · have hsub : Subsingleton Γ.graph.Point := by
        constructor
        intro x y
        cases x with
        | edge eb _ => exact absurd ⟨eb⟩ hE
        | ray rb _ => exact absurd ⟨rb⟩ hR
        | vertex u =>
          cases y with
          | edge eb _ => exact absurd ⟨eb⟩ hE
          | ray rb _ => exact absurd ⟨rb⟩ hR
          | vertex v =>
            obtain ⟨w⟩ := Γ.isConnected.2 u v
            cases w with
            | nil _ => rfl
            | consFwd eb _ _ => exact absurd ⟨eb⟩ hE
            | consBwd eb _ _ => exact absurd ⟨eb⟩ hE
      have h01 : (0 : Fin n → ℝ) = fun _ ↦ (1 : ℝ) :=
        hθ.symm.injective (Subsingleton.elim _ _)
      have h0 := congrFun h01 ⟨0, by omega⟩
      norm_num at h0

end EvaluationAndCoordinateMap

/-! ### Example 3.14 (`ex1`, `main.tex:535-546`) -/

section Example314

/-- Verbatim piecewise formula for `f₂` in Example 3.14 (`main.tex:539`), with the third clause
`-t` for `t > 1` (which also conflicts with `0` at `t = 1`). -/
noncomputable def example_3_14_verbatim_f2 (t : ℝ) : ℝ :=
  if t ≤ 0 then t else if t ≤ 1 then 0 else -t

/-- Definitional unfolding of `example_3_14_verbatim_f2`. -/
theorem example_3_14_verbatim_f2_def (t : ℝ) :
    example_3_14_verbatim_f2 t = if t ≤ 0 then t else if t ≤ 1 then 0 else -t := by
  rfl

/-- Counterexample witnessing the discontinuity in the verbatim formula of Example 3.14
(`main.tex:539`): `example_3_14_verbatim_f2` jumps from `0` at `t = 1` to `-1` as `t → 1⁺`, so it is
not continuous and cannot represent a rational function on `[-∞, ∞]`. -/
theorem example_3_14_verbatim_not_continuous : ¬ Continuous example_3_14_verbatim_f2 := by
  intro hcont
  let u : ℕ → ℝ := fun k ↦ 1 + 1 / ((k : ℝ) + 1)
  have hu_tend : Tendsto u atTop (𝓝 (1 : ℝ)) := by
    have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [u, add_zero] using tendsto_const_nhds.add hinv
  have h1 : Tendsto (fun k ↦ example_3_14_verbatim_f2 (u k)) atTop
      (𝓝 (example_3_14_verbatim_f2 1)) :=
    hcont.continuousAt.tendsto.comp hu_tend
  have hval : ∀ k : ℕ, example_3_14_verbatim_f2 (u k) = -u k := fun k ↦ by
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hnot0 : ¬ (u k ≤ 0) := by dsimp only [u]; linarith
    have hnot1 : ¬ (u k ≤ 1) := by dsimp only [u]; linarith
    simp [example_3_14_verbatim_f2, hnot0, hnot1]
  have h2 : Tendsto (fun k ↦ example_3_14_verbatim_f2 (u k)) atTop (𝓝 (-1 : ℝ)) := by
    simp only [hval]
    exact hu_tend.neg
  have heq : example_3_14_verbatim_f2 1 = -1 := tendsto_nhds_unique h1 h2
  have h0 : example_3_14_verbatim_f2 1 = 0 := by norm_num [example_3_14_verbatim_f2]
  linarith

/-- Standard real coordinate on `realLineCurve.graph.Point`, identifying the vertex with `0`,
the `true` ray with `(0, +∞)`, and the `false` ray with `(-∞, 0)`. -/
def realLineCoord : realLineCurve.graph.Point → ℝ
  | .vertex _ => 0
  | .edge e _ => Empty.elim e
  | .ray true s => s.1
  | .ray false s => -s.1

/-- Definitional unfolding of `realLineCoord`. -/
theorem realLineCoord_def (x : realLineCurve.graph.Point) :
    realLineCoord x = match x with
      | .vertex _ => 0
      | .edge e _ => Empty.elim e
      | .ray true s => s.1
      | .ray false s => -s.1 := by
  cases x <;> rfl

private lemma realLineCoord_injective : Function.Injective realLineCoord := by
  intro x y hxy
  cases x with
  | edge e _ => exact Empty.elim e
  | vertex u =>
    cases y with
    | edge e _ => exact Empty.elim e
    | vertex v => cases u; cases v; rfl
    | ray r s =>
      have hs : (0 : ℝ) < s.1 := s.2
      cases r <;> (simp [realLineCoord] at hxy; linarith)
  | ray r₁ s₁ =>
    have hs₁ : (0 : ℝ) < s₁.1 := s₁.2
    cases y with
    | edge e _ => exact Empty.elim e
    | vertex v =>
      cases r₁ <;> (simp [realLineCoord] at hxy; linarith)
    | ray r₂ s₂ =>
      have hs₂ : (0 : ℝ) < s₂.1 := s₂.2
      cases r₁ <;> cases r₂
      · simp only [realLineCoord, neg_inj] at hxy; exact congrArg _ (Subtype.ext hxy)
      · simp only [realLineCoord] at hxy; linarith
      · simp only [realLineCoord] at hxy; linarith
      · simp only [realLineCoord] at hxy; exact congrArg _ (Subtype.ext hxy)

private lemma realLineCoord_rayMap_true {t : ℝ} (ht : 0 ≤ t) :
    realLineCoord (realLineCurve.graph.rayMap true t) = t := by
  by_cases h0 : t ≤ 0
  · have ht0 := le_antisymm h0 ht; subst ht0; simp [MetricGraph.rayMap_def, realLineCoord]
  · simp [MetricGraph.rayMap_def, h0, realLineCoord]

private lemma realLineCoord_rayMap_false {t : ℝ} (ht : 0 ≤ t) :
    realLineCoord (realLineCurve.graph.rayMap false t) = -t := by
  by_cases h0 : t ≤ 0
  · have ht0 := le_antisymm h0 ht; subst ht0; simp [MetricGraph.rayMap_def, realLineCoord]
  · simp [MetricGraph.rayMap_def, h0, realLineCoord]

private lemma isPiecewiseIntegralAffine_realLineCoord :
    realLineCurve.graph.IsPiecewiseIntegralAffine realLineCoord := by
  have hPA : realLineCurve.graph.IsPiecewiseAffine realLineCoord := by
    refine ⟨fun e ↦ Empty.elim e, fun r ↦ ?_⟩
    cases r
    · exact (MetricGraph.isPiecewiseAffineOnIci_affine (-1) 0).congr fun t ht ↦ by
        rw [realLineCoord_rayMap_false ht]; ring
    · exact (MetricGraph.isPiecewiseAffineOnIci_affine 1 0).congr fun t ht ↦ by
        rw [realLineCoord_rayMap_true ht]; ring
  refine ⟨hPA, fun e ↦ Empty.elim e, fun r t ht ↦ ?_⟩
  have hlt : t < max 1 (t + 1) := lt_of_lt_of_le (lt_add_one t) (le_max_right 1 (t + 1))
  cases r
  · refine ⟨-1, ?_⟩
    rw [MetricGraph.rightSlopeOnIci_def,
      MetricGraph.rightSlopeOnIcc_eq_of_eq_mul_add (m := -1) (c := 0) le_rfl le_rfl ht hlt
        (fun s hs ↦ by rw [realLineCoord_rayMap_false hs.1]; ring)]
    norm_num
  · refine ⟨1, ?_⟩
    rw [MetricGraph.rightSlopeOnIci_def,
      MetricGraph.rightSlopeOnIcc_eq_of_eq_mul_add (m := 1) (c := 0) le_rfl le_rfl ht hlt
        (fun s hs ↦ by rw [realLineCoord_rayMap_true hs.1]; ring)]
    norm_num

/-- First rational function `f₁` of Example 3.14 (`main.tex:539`) on `realLineCurve`:
`f₁(t) = 0` for `t ≤ 0`, `f₁(t) = t` for `0 ≤ t ≤ 1`, and `f₁(t) = 1` for `t ≥ 1`. -/
noncomputable def example_3_14_f1 : realLineCurve.RatFunc :=
  .finite (fun x ↦ min (max (realLineCoord x) 0) 1)
    (isPiecewiseIntegralAffine_min
      (isPiecewiseIntegralAffine_max isPiecewiseIntegralAffine_realLineCoord
        (isPiecewiseIntegralAffine_const realLineCurve.graph 0))
      (isPiecewiseIntegralAffine_const realLineCurve.graph 1))

/-- Repaired continuous second rational function `f₂` of Example 3.14 (`main.tex:539`) on
`realLineCurve`: `f₂(t) = t` for `t ≤ 0`, `f₂(t) = 0` for `0 ≤ t ≤ 1`, and `f₂(t) = 1 - t` for
`t ≥ 1`. -/
noncomputable def example_3_14_f2 : realLineCurve.RatFunc :=
  .finite (fun x ↦ min (min (realLineCoord x) 0) (1 - realLineCoord x))
    (isPiecewiseIntegralAffine_min
      (isPiecewiseIntegralAffine_min isPiecewiseIntegralAffine_realLineCoord
        (isPiecewiseIntegralAffine_const realLineCurve.graph 0))
      ((isPiecewiseIntegralAffine_const realLineCurve.graph 1).sub
        isPiecewiseIntegralAffine_realLineCoord))

/-- Both functions of the repaired Example 3.14 are nonzero elements of `realLineCurve.RatFunc`. -/
theorem example_3_14_ne_zero : ∀ i : Fin 2, (![example_3_14_f1, example_3_14_f2] i) ≠ 0 := by
  intro i h0
  rw [TropicalCurve.RatFunc.zero_eq_bot] at h0
  fin_cases i <;>
    (dsimp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, example_3_14_f1, example_3_14_f2] at h0; cases h0)

/-- **Example 3.14** (`ex1`, `main.tex:535-546`, repaired continuous version): on `realLineCurve`,
the pair `(f₁, f₂)` does not generate `realLineCurve.RatFunc` (the induced homomorphism `ψ` is not
surjective), yet the coordinate map `θ` satisfies `Set.range θ = V(Ker ψ)`, is injective, and is a
local lattice isometry. Thus the converse of Proposition 3.12(5) fails. -/
theorem example_3_14 :
    let f : Fin 2 → realLineCurve.RatFunc := ![example_3_14_f1, example_3_14_f2]
    let ψ := curveEvalHom realLineCurve f example_3_14_ne_zero
    let θ := curveCoordMap realLineCurve f
    ¬ Function.Surjective ψ ∧
      ¬ GeneratesRatFunc realLineCurve f ∧
      Set.range θ = congruenceVariety (RingCon.ker ψ.toRingHom) ∧
      Function.Injective θ ∧
      realLineCurve.IsLocalLatticeIsometry θ := by
  dsimp only
  set f : Fin 2 → realLineCurve.RatFunc := ![example_3_14_f1, example_3_14_f2]
  set ψ := curveEvalHom realLineCurve f example_3_14_ne_zero
  set θ := curveCoordMap realLineCurve f
  have hθ0 : ∀ x, θ x 0 = min (max (realLineCoord x) 0) 1 := fun x ↦
    curveCoordMap_eq_val_of_finite realLineCurve f (i := 0) rfl x
  have hθ1 : ∀ x, θ x 1 = min (min (realLineCoord x) 0) (1 - realLineCoord x) := fun x ↦
    curveCoordMap_eq_val_of_finite realLineCurve f (i := 1) rfl x
  have hθ_le0 : ∀ x, realLineCoord x ≤ 0 → θ x 0 = 0 ∧ θ x 1 = realLineCoord x := fun x ht ↦ by
    rw [hθ0, hθ1]
    exact ⟨by rw [max_eq_right ht, min_eq_left zero_le_one],
      by rw [min_eq_left ht, min_eq_left (by linarith)]⟩
  have hθ_Icc : ∀ x, 0 ≤ realLineCoord x → realLineCoord x ≤ 1 →
      θ x 0 = realLineCoord x ∧ θ x 1 = 0 := fun x h0 h1 ↦ by
    rw [hθ0, hθ1]
    exact ⟨by rw [max_eq_left h0, min_eq_left h1],
      by rw [min_eq_right h0, min_eq_left (by linarith)]⟩
  have hθ_ge1 : ∀ x, 1 ≤ realLineCoord x → θ x 0 = 1 ∧ θ x 1 = 1 - realLineCoord x := fun x ht ↦ by
    rw [hθ0, hθ1]
    exact ⟨by rw [max_eq_left (by linarith), min_eq_right ht],
      by rw [min_eq_right (show 0 ≤ realLineCoord x by linarith), min_eq_right (by linarith)]⟩
  have hnot_surj : ¬ Function.Surjective ψ := by
    intro hsurj
    obtain ⟨g, hg⟩ := hsurj (.finite realLineCoord isPiecewiseIntegralAffine_realLineCoord)
    have hg0 : g ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero, TropicalCurve.RatFunc.zero_eq_bot] at hg
      cases hg
    obtain ⟨K, hK⟩ := Tropical.RatFunc.exists_lipschitzWith_evalToReal hg0
    have heval : ∀ x, Tropical.RatFunc.evalToReal g (θ x) = realLineCoord x := fun x ↦ by
      have h1 := prop_3_12_part1 realLineCurve f example_3_14_ne_zero g x
      rw [hg, TropicalCurve.RatFunc.evalFinite_finite] at h1
      rw [Tropical.RatFunc.evalToReal_def, ← h1, MaxTropical.untrop_trop, WithBot.unbotD_coe]
    let M : ℝ := (K : ℝ) + 1
    have hMpos : 0 < M := by positivity
    let x₁ := realLineCurve.graph.rayMap false M
    let x₂ := realLineCurve.graph.rayMap true (1 + M)
    have hc₁ : realLineCoord x₁ = -M := realLineCoord_rayMap_false hMpos.le
    have hc₂ : realLineCoord x₂ = 1 + M := realLineCoord_rayMap_true (by linarith)
    have hθ₁_eq := hθ_le0 x₁ (by linarith)
    have hθ₂_eq := hθ_ge1 x₂ (by linarith)
    have hdist_le : dist (θ x₁) (θ x₂) ≤ 1 := by
      rw [dist_pi_le_iff zero_le_one]
      intro i
      fin_cases i
      · simp [Real.dist_eq, hθ₁_eq.1, hθ₂_eq.1]
      · simp [hθ₁_eq.2, hθ₂_eq.2, hc₁, hc₂]
    have hlip := hK.dist_le_mul (θ x₁) (θ x₂)
    rw [heval x₁, heval x₂, hc₁, hc₂, Real.dist_eq,
      show -M - (1 + M) = -(1 + 2 * M) by ring, abs_neg, abs_of_pos (by linarith)] at hlip
    have hK1 : (K : ℝ) * dist (θ x₁) (θ x₂) ≤ (K : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hdist_le K.coe_nonneg
    linarith
  have hnot_gen : ¬ GeneratesRatFunc realLineCurve f := by
    rwa [generatesRatFunc_iff_surjective_curveEvalHom realLineCurve f example_3_14_ne_zero]
  have hrange : Set.range θ =
      ({p : Fin 2 → ℝ | p 0 = 0 ∧ p 1 ≤ 0} ∪
        {p : Fin 2 → ℝ | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 = 0}) ∪
        {p : Fin 2 → ℝ | p 0 = 1 ∧ p 1 ≤ 0} := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      rcases le_or_gt (realLineCoord x) 0 with ht0 | ht0
      · left; left; exact ⟨(hθ_le0 x ht0).1, (hθ_le0 x ht0).2.le.trans ht0⟩
      · rcases le_or_gt (realLineCoord x) 1 with ht1 | ht1
        · left; right
          exact ⟨⟨(hθ_Icc x ht0.le ht1).1 ▸ ht0.le, (hθ_Icc x ht0.le ht1).1 ▸ ht1⟩,
            (hθ_Icc x ht0.le ht1).2⟩
        · right
          exact ⟨(hθ_ge1 x ht1.le).1, by linarith [(hθ_ge1 x ht1.le).2]⟩
    · rintro ((⟨hp0, hp1⟩ | ⟨⟨hp0a, hp0b⟩, hp1⟩) | ⟨hp0, hp1⟩)
      · refine ⟨realLineCurve.graph.rayMap false (-p 1), ?_⟩
        have hc : realLineCoord (realLineCurve.graph.rayMap false (-p 1)) = p 1 := by
          rw [realLineCoord_rayMap_false (neg_nonneg.mpr hp1), neg_neg]
        have h := hθ_le0 _ (hc ▸ hp1)
        ext i; fin_cases i
        · exact h.1.trans hp0.symm
        · exact h.2.trans hc
      · refine ⟨realLineCurve.graph.rayMap true (p 0), ?_⟩
        have hc := realLineCoord_rayMap_true hp0a
        have h := hθ_Icc _ (by rw [hc]; exact hp0a) (by rw [hc]; exact hp0b)
        ext i; fin_cases i
        · exact h.1.trans hc
        · exact h.2.trans hp1.symm
      · refine ⟨realLineCurve.graph.rayMap true (1 - p 1), ?_⟩
        have hc := realLineCoord_rayMap_true (by linarith : 0 ≤ 1 - p 1)
        have h := hθ_ge1 _ (by linarith)
        ext i; fin_cases i
        · exact h.1.trans hp0.symm
        · dsimp only [Fin.mk_one]; linarith [h.2]
  have hclosed : IsClosed (Set.range θ) := by
    rw [hrange]
    refine ((IsClosed.inter (isClosed_eq (continuous_apply 0) continuous_const)
      (isClosed_le (continuous_apply 1) continuous_const)).union
      (IsClosed.inter (isClosed_Icc.preimage (continuous_apply 0))
        (isClosed_eq (continuous_apply 1) continuous_const))).union
      (IsClosed.inter (isClosed_eq (continuous_apply 0) continuous_const)
        (isClosed_le (continuous_apply 1) continuous_const))
  have hvar : Set.range θ = congruenceVariety (RingCon.ker ψ.toRingHom) :=
    (congruenceVariety_ker_eq_range_of_isClosed realLineCurve f example_3_14_ne_zero hclosed).symm
  have hinj : Function.Injective θ := by
    intro x y hxy
    apply realLineCoord_injective
    have h0 := congrFun hxy 0
    have h1 := congrFun hxy 1
    rcases le_or_gt (realLineCoord x) 0 with htx0 | htx0 <;>
      rcases le_or_gt (realLineCoord y) 0 with hty0 | hty0
    · linarith [(hθ_le0 x htx0).2, (hθ_le0 y hty0).2]
    · rcases le_or_gt (realLineCoord y) 1 with hty1 | hty1
      · linarith [(hθ_le0 x htx0).1, (hθ_Icc y hty0.le hty1).1]
      · linarith [(hθ_le0 x htx0).1, (hθ_ge1 y hty1.le).1]
    · rcases le_or_gt (realLineCoord x) 1 with htx1 | htx1
      · linarith [(hθ_Icc x htx0.le htx1).1, (hθ_le0 y hty0).1]
      · linarith [(hθ_ge1 x htx1.le).1, (hθ_le0 y hty0).1]
    · rcases le_or_gt (realLineCoord x) 1 with htx1 | htx1 <;>
        rcases le_or_gt (realLineCoord y) 1 with hty1 | hty1
      · linarith [(hθ_Icc x htx0.le htx1).1, (hθ_Icc y hty0.le hty1).1]
      · linarith [(hθ_Icc x htx0.le htx1).2, (hθ_ge1 y hty1.le).2]
      · linarith [(hθ_ge1 x htx1.le).2, (hθ_Icc y hty0.le hty1).2]
      · linarith [(hθ_ge1 x htx1.le).2, (hθ_ge1 y hty1.le).2]
  have hiso : realLineCurve.IsLocalLatticeIsometry θ := by
    rw [TropicalCurve.isLocalLatticeIsometry_iff]
    refine ⟨fun i ↦ ?_, fun e ↦ Empty.elim e, fun r t ht ↦ ?_⟩
    · fin_cases i
      · have hfun : (fun x ↦ θ x 0) = fun x ↦ min (max (realLineCoord x) 0) 1 := funext hθ0
        change realLineCurve.graph.IsPiecewiseAffine (fun x ↦ θ x 0)
        rw [hfun]
        exact (isPiecewiseIntegralAffine_min
          (isPiecewiseIntegralAffine_max isPiecewiseIntegralAffine_realLineCoord
            (isPiecewiseIntegralAffine_const realLineCurve.graph 0))
          (isPiecewiseIntegralAffine_const realLineCurve.graph 1)).isPiecewiseAffine
      · have hfun : (fun x ↦ θ x 1) =
            fun x ↦ min (min (realLineCoord x) 0) (1 - realLineCoord x) := funext hθ1
        change realLineCurve.graph.IsPiecewiseAffine (fun x ↦ θ x 1)
        rw [hfun]
        exact (isPiecewiseIntegralAffine_min
          (isPiecewiseIntegralAffine_min isPiecewiseIntegralAffine_realLineCoord
            (isPiecewiseIntegralAffine_const realLineCurve.graph 0))
          ((isPiecewiseIntegralAffine_const realLineCurve.graph 1).sub
            isPiecewiseIntegralAffine_realLineCoord)).isPiecewiseAffine
    · have hlt : t < max 1 (t + 1) := lt_of_lt_of_le (lt_add_one t) (le_max_right 1 (t + 1))
      rw [isPrimitiveIntVec_iff]
      cases r
      · refine ⟨![0, -1], fun i ↦ ?_, by decide⟩
        fin_cases i
        · simp only [Fin.zero_eta, Matrix.cons_val_zero, Int.cast_zero]
          rw [MetricGraph.rightSlopeOnIci_def]
          refine MetricGraph.rightSlopeOnIcc_eq_of_affine ht hlt zero_lt_one fun s hs ↦ ?_
          have hst : 0 ≤ s := le_trans ht hs.1
          rw [(hθ_le0 _ (by rw [realLineCoord_rayMap_false hst]; linarith)).1,
            (hθ_le0 _ (by rw [realLineCoord_rayMap_false ht]; linarith)).1]; ring
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
            Int.cast_neg, Int.cast_one]
          rw [MetricGraph.rightSlopeOnIci_def]
          refine MetricGraph.rightSlopeOnIcc_eq_of_affine ht hlt zero_lt_one fun s hs ↦ ?_
          have hst : 0 ≤ s := le_trans ht hs.1
          rw [(hθ_le0 _ (by rw [realLineCoord_rayMap_false hst]; linarith)).2,
            (hθ_le0 _ (by rw [realLineCoord_rayMap_false ht]; linarith)).2,
            realLineCoord_rayMap_false hst, realLineCoord_rayMap_false ht]; ring
      · by_cases ht1 : t < 1
        · refine ⟨![1, 0], fun i ↦ ?_, by decide⟩
          fin_cases i
          · simp only [Fin.zero_eta, Matrix.cons_val_zero, Int.cast_one]
            rw [MetricGraph.rightSlopeOnIci_def]
            refine MetricGraph.rightSlopeOnIcc_eq_of_affine ht hlt (sub_pos.mpr ht1) fun s hs ↦ ?_
            have hst : 0 ≤ s := le_trans ht hs.1
            have hs1 : s ≤ 1 := by linarith [hs.2.trans (min_le_right _ _)]
            rw [(hθ_Icc _ (by rw [realLineCoord_rayMap_true hst]; exact hst)
                (by rw [realLineCoord_rayMap_true hst]; exact hs1)).1,
              (hθ_Icc _ (by rw [realLineCoord_rayMap_true ht]; exact ht)
                (by rw [realLineCoord_rayMap_true ht]; exact ht1.le)).1,
              realLineCoord_rayMap_true hst, realLineCoord_rayMap_true ht]; ring
          · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_zero]
            rw [MetricGraph.rightSlopeOnIci_def]
            refine MetricGraph.rightSlopeOnIcc_eq_of_affine ht hlt (sub_pos.mpr ht1) fun s hs ↦ ?_
            have hst : 0 ≤ s := le_trans ht hs.1
            have hs1 : s ≤ 1 := by linarith [hs.2.trans (min_le_right _ _)]
            rw [(hθ_Icc _ (by rw [realLineCoord_rayMap_true hst]; exact hst)
                (by rw [realLineCoord_rayMap_true hst]; exact hs1)).2,
              (hθ_Icc _ (by rw [realLineCoord_rayMap_true ht]; exact ht)
                (by rw [realLineCoord_rayMap_true ht]; exact ht1.le)).2]; ring
        · have htge : 1 ≤ t := not_lt.mp ht1
          refine ⟨![0, -1], fun i ↦ ?_, by decide⟩
          fin_cases i
          · simp only [Fin.zero_eta, Matrix.cons_val_zero, Int.cast_zero]
            rw [MetricGraph.rightSlopeOnIci_def]
            refine MetricGraph.rightSlopeOnIcc_eq_of_affine ht hlt zero_lt_one fun s hs ↦ ?_
            have hsge : 1 ≤ s := le_trans htge hs.1
            rw [(hθ_ge1 _ (by rw [realLineCoord_rayMap_true (by linarith)]; exact hsge)).1,
              (hθ_ge1 _ (by rw [realLineCoord_rayMap_true (by linarith)]; exact htge)).1]; ring
          · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
              Int.cast_neg, Int.cast_one]
            rw [MetricGraph.rightSlopeOnIci_def]
            refine MetricGraph.rightSlopeOnIcc_eq_of_affine ht hlt zero_lt_one fun s hs ↦ ?_
            have hsge : 1 ≤ s := le_trans htge hs.1
            rw [(hθ_ge1 _ (by rw [realLineCoord_rayMap_true (by linarith)]; exact hsge)).2,
              (hθ_ge1 _ (by rw [realLineCoord_rayMap_true (by linarith)]; exact htge)).2,
              realLineCoord_rayMap_true (by linarith), realLineCoord_rayMap_true (by linarith)]
            ring
  exact ⟨hnot_surj, hnot_gen, hvar, hinj, hiso⟩

end Example314

end Papers.arxiv_2305_04204

end
