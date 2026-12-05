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
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Topology.Homeomorph.Defs

/-!
# Pullbacks on Function Algebras and Examples (`arXiv:2305.04204`, Section 3.21–3.23)

Formalization of the closing subsection of Section 3 (`main.tex:851-966`) of Song JuAe,
*Congruences on tropical rational function semifields and tropical curves* (`arXiv:2305.04204`):
the function `Trop`-algebra `V → Trop` (`F(V, T)`), the canonical embedding
`(vanishingCon V).Quotient →ₐ[Trop] (V → Trop)`, Proposition 3.21 (`prop3`) on pullbacks along
maps induced by tuples of tropical rational functions, and Examples 3.22 (`ex2`) and 3.23 (`ex3`)
demonstrating sharpness of the closed-image and rational-inverse hypotheses.

## Main declarations

* `Papers.arxiv_2305_04204.quotientToFun`, `Papers.arxiv_2305_04204.quotientToFun_injective`:
  canonical injective `Trop`-algebra embedding `(vanishingCon V).Quotient →ₐ[Trop] (V → Trop)`
  (`main.tex:853-878`).
* `Papers.arxiv_2305_04204.pullback`, `Papers.arxiv_2305_04204.pullbackHom`,
  `Papers.arxiv_2305_04204.pullbackEquiv`: pullback maps and induced algebra
  homomorphisms/isomorphisms.
* `Papers.arxiv_2305_04204.prop_3_21_part1`, `prop_3_21_part2`, `prop_3_21_part3`,
  `prop_3_21_part4`, `prop_3_21_part5`, `prop_3_21`: Proposition 3.21 (`prop3`, `main.tex:856-924`).
* `Papers.arxiv_2305_04204.ex2V`, `ex2W`, `ex2Theta`, `ex2PullbackHom`, `example_3_22`:
  Example 3.22 (`ex2`, `main.tex:928-951`), showing injectivity of pullback without surjectivity
  onto `V` and failure of surjectivity onto the quotient algebra.
* `Papers.arxiv_2305_04204.ex3V`, `ex3W`, `ex3Homeomorph`, `ex3PullbackHom`, `example_3_23`:
  Example 3.23 (`ex3`, `main.tex:955-966`), showing a homeomorphism induced by `Y ^ 2` whose
  inverse is not induced by any tropical rational function and whose pullback is not surjective.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_04204

/-! ### Function algebra `V → Trop` and natural embedding (`main.tex:853-878`) -/

/-- Canonical `Trop`-algebra homomorphism embedding `(vanishingCon V).Quotient` into the function
algebra `V → Trop` (`F(V, T)`, `main.tex:853-878`) via evaluation at points of `V`. -/
noncomputable def quotientToFun {n : ℕ} (V : Set (Fin n → ℝ)) :
    (vanishingCon V).Quotient →ₐ[Trop] (V → Trop) where
  toFun q x :=
    Tropical.RatFunc.quotientEvalReal
      (Tropical.RatFunc.subset_congruenceVariety_vanishingCon V x.2) q
  map_one' := funext fun x ↦
    map_one (Tropical.RatFunc.quotientEvalReal
      (Tropical.RatFunc.subset_congruenceVariety_vanishingCon V x.2))
  map_mul' p q := funext fun x ↦
    map_mul (Tropical.RatFunc.quotientEvalReal
      (Tropical.RatFunc.subset_congruenceVariety_vanishingCon V x.2)) p q
  map_zero' := funext fun x ↦
    map_zero (Tropical.RatFunc.quotientEvalReal
      (Tropical.RatFunc.subset_congruenceVariety_vanishingCon V x.2))
  map_add' p q := funext fun x ↦
    map_add (Tropical.RatFunc.quotientEvalReal
      (Tropical.RatFunc.subset_congruenceVariety_vanishingCon V x.2)) p q
  commutes' t := funext fun x ↦
    AlgHom.commutes (Tropical.RatFunc.quotientEvalReal
      (Tropical.RatFunc.subset_congruenceVariety_vanishingCon V x.2)) t

/-- Definitional unfolding of `quotientToFun`. -/
theorem quotientToFun_def {n : ℕ} (V : Set (Fin n → ℝ)) (q : (vanishingCon V).Quotient) (x : V) :
    quotientToFun V q x =
      Tropical.RatFunc.quotientEvalReal
        (Tropical.RatFunc.subset_congruenceVariety_vanishingCon V x.2) q := by
  rfl

/-- Evaluation formula for `quotientToFun` at a point `x : V`. -/
@[simp]
theorem quotientToFun_apply {n : ℕ} (V : Set (Fin n → ℝ)) (q : (vanishingCon V).Quotient) (x : V) :
    quotientToFun V q x =
      Tropical.RatFunc.quotientEvalReal
        (Tropical.RatFunc.subset_congruenceVariety_vanishingCon V x.2) q := by
  rfl

/-- Evaluating `quotientToFun V` on the quotient class of a rational function `f` recovers
`Tropical.RatFunc.evalReal x.1 f`. -/
theorem quotientToFun_mk {n : ℕ} (V : Set (Fin n → ℝ)) (f : TropRatFunc n) (x : V) :
    quotientToFun V ((vanishingCon V).mkₐ Trop f) x = Tropical.RatFunc.evalReal x.1 f :=
  Tropical.RatFunc.quotientEvalReal_mk
    (Tropical.RatFunc.subset_congruenceVariety_vanishingCon V x.2) f

/-- The natural `Trop`-algebra homomorphism `quotientToFun V : (vanishingCon V).Quotient →ₐ (V →
Trop)` is injective (`main.tex:878`). -/
theorem quotientToFun_injective {n : ℕ} (V : Set (Fin n → ℝ)) :
    Function.Injective (quotientToFun V) := by
  intro a b hab
  have hsurj : Function.Surjective ((vanishingCon V).mkₐ Trop) := (vanishingCon V).mkₐ_surjective
  obtain ⟨f, rfl⟩ := hsurj a
  obtain ⟨g, rfl⟩ := hsurj b
  refine Quotient.sound' ((Tropical.RatFunc.vanishingCon_apply V f g).mpr fun x hx ↦ ?_)
  have h := congrFun hab ⟨x, hx⟩
  rwa [quotientToFun_mk, quotientToFun_mk] at h

/-- If `V ⊆ (Fin n → ℝ)` is nonempty, then `(vanishingCon V).Quotient` is a semifield over `Trop`
(`main.tex:889-891`). -/
theorem isSemifieldOverTrop_vanishingCon_of_nonempty {n : ℕ} {V : Set (Fin n → ℝ)}
    (hV : V.Nonempty) : IsSemifieldOverTrop (vanishingCon V).Quotient := by
  have hne : (congruenceVariety (vanishingCon V)).Nonempty :=
    hV.mono (Tropical.RatFunc.subset_congruenceVariety_vanishingCon V)
  obtain ⟨_, hsf, hinj⟩ := Tropical.RatFunc.quotient_semifield_over_trop_of_nonempty hne
  exact (isSemifieldOverTrop_iff _).mpr ⟨hsf, hinj⟩

/-! ### Proposition 3.21: Pullbacks along rational maps (`prop3`, `main.tex:856-924`) -/

/-- The pullback `Trop`-algebra homomorphism `θ* : (vanishingCon V).Quotient →ₐ[Trop] (W → Trop)`
sending `q ↦ fun y ↦ quotientToFun V q (θ y)` (`main.tex:860`). -/
noncomputable def pullback {n m : ℕ} {V : Set (Fin n → ℝ)} {W : Set (Fin m → ℝ)} (θ : W → V) :
    (vanishingCon V).Quotient →ₐ[Trop] (W → Trop) where
  toFun q y := quotientToFun V q (θ y)
  map_one' := funext fun y ↦ by simp
  map_mul' p q := funext fun y ↦ by simp
  map_zero' := funext fun y ↦ by simp
  map_add' p q := funext fun y ↦ by simp
  commutes' t := funext fun y ↦ by
    rw [AlgHom.commutes]
    rfl

/-- Definitional unfolding of `pullback`. -/
theorem pullback_def {n m : ℕ} {V : Set (Fin n → ℝ)} {W : Set (Fin m → ℝ)} (θ : W → V)
    (q : (vanishingCon V).Quotient) (y : W) :
    pullback θ q y = quotientToFun V q (θ y) := by
  rfl

/-- Evaluation formula for `pullback θ`. -/
@[simp]
theorem pullback_apply {n m : ℕ} {V : Set (Fin n → ℝ)} {W : Set (Fin m → ℝ)} (θ : W → V)
    (q : (vanishingCon V).Quotient) (y : W) :
    pullback θ q y = quotientToFun V q (θ y) := by
  rfl

private lemma trop_coe_ne_zero (r : ℝ) : MaxTropical.trop (r : WithBot ℝ) ≠ 0 := fun h ↦ by
  simpa using congrArg MaxTropical.untrop h

private lemma vanishingCon_mkₐ_surjective {n : ℕ} (V : Set (Fin n → ℝ)) :
    Function.Surjective ((vanishingCon V).mkₐ Trop) :=
  (vanishingCon V).mkₐ_surjective

private lemma evalReal_aeval_eq_eval {n m : ℕ} (r : Fin n → TropRatFunc m)
    (x : Fin m → ℝ) (p : TropPoly n) :
    Tropical.RatFunc.evalReal x (MvPolynomial.aeval r p) =
      MvPolynomial.eval (fun i ↦ Tropical.RatFunc.evalReal x (r i)) p := by
  have h :
      (Tropical.RatFunc.evalReal x).comp (MvPolynomial.aeval r) =
        MvPolynomial.aeval (fun i ↦ Tropical.RatFunc.evalReal x (r i)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  have hp := AlgHom.congr_fun h p
  rw [AlgHom.comp_apply] at hp
  simpa [MvPolynomial.coe_aeval_eq_eval] using hp

private noncomputable def substRatFunc {n m : ℕ} (r : Fin n → TropRatFunc m)
    (hr : ∀ i : Fin n, r i ≠ 0) : TropRatFunc n →ₐ[Trop] TropRatFunc m :=
  Tropical.RatFunc.liftFromEval (MvPolynomial.aeval r)
    (fun p q hpq ↦ by
      change MvPolynomial.aeval r p = MvPolynomial.aeval r q
      refine Tropical.RatFunc.ext_real fun x ↦ ?_
      rw [evalReal_aeval_eq_eval, evalReal_aeval_eq_eval]
      exact (Tropical.polyEvalCon_apply (Fin n) Set.univ p q).mp hpq
        (fun i ↦ Tropical.RatFunc.evalReal x (r i)) (Set.mem_univ _))
    (fun p hp hzero ↦ by
      have hpf : Tropical.polyFuncMk (Fin n) p ≠ 0 := fun h0 ↦
        hp ((Tropical.polyEvalCon_apply (Fin n) Set.univ p 0).mpr fun x _ ↦ by
          have h' := (Tropical.polyFuncMk_eq_iff (p := p) (q := 0)).mp (by simpa using h0) x
          simpa using h')
      let x0 : Fin m → ℝ := fun _ ↦ 0
      let z : Fin n → ℝ := fun i ↦ Tropical.RatFunc.evalToReal (r i) x0
      have hev : Tropical.RatFunc.evalReal x0 (MvPolynomial.aeval r p) = 0 := by
        rw [hzero, map_zero]
      rw [evalReal_aeval_eq_eval] at hev
      have hz : (fun i ↦ Tropical.RatFunc.evalReal x0 (r i)) =
          fun i ↦ MaxTropical.trop (z i : WithBot ℝ) :=
        funext fun i ↦ (Tropical.RatFunc.trop_evalToReal_of_ne_zero (hr i) x0).symm
      rw [hz] at hev
      exact Tropical.PolyFunc.evalReal_ne_zero_of_ne_zero hpf z (by
        simpa [Tropical.PolyFunc.evalReal_mk] using hev))

private lemma evalReal_substRatFunc {n m : ℕ} {V : Set (Fin n → ℝ)} {W : Set (Fin m → ℝ)}
    (r : Fin n → TropRatFunc m) (hr : ∀ i : Fin n, r i ≠ 0) (θ : W → V)
    (hθr : ∀ (y : W) (i : Fin n),
      Tropical.RatFunc.evalReal y.1 (r i) = MaxTropical.trop ((θ y).1 i : WithBot ℝ))
    (y : W) (g : TropRatFunc n) :
    Tropical.RatFunc.evalReal y.1 (substRatFunc r hr g) =
      Tropical.RatFunc.evalReal (θ y).1 g := by
  have hcomp :
      (Tropical.RatFunc.evalReal y.1).comp (substRatFunc r hr) =
        Tropical.RatFunc.evalReal (θ y).1 := by
    apply Tropical.RatFunc.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, substRatFunc, Tropical.RatFunc.liftFromEval_X,
      MvPolynomial.aeval_X, Tropical.RatFunc.evalReal_X]
    exact hθr y i
  exact AlgHom.congr_fun hcomp g

/-- The factored pullback `Trop`-algebra homomorphism
`(vanishingCon V).Quotient →ₐ[Trop] (vanishingCon W).Quotient` induced by `f₁, ..., fₙ`
satisfying `θ(y) = (f₁(y), ..., fₙ(y)) ∈ V` (`main.tex:865, 880-887`). -/
noncomputable def pullbackHom {n m : ℕ} {V : Set (Fin n → ℝ)} {W : Set (Fin m → ℝ)}
    (hW : W.Nonempty) (f : Fin n → (vanishingCon W).Quotient) (θ : W → V)
    (hθ : ∀ (y : W) (i : Fin n),
      quotientToFun W (f i) y = MaxTropical.trop ((θ y).1 i : WithBot ℝ)) :
    (vanishingCon V).Quotient →ₐ[Trop] (vanishingCon W).Quotient := by
  classical
  let r : Fin n → TropRatFunc m := fun i ↦
    Classical.choose (vanishingCon_mkₐ_surjective W (f i))
  have hr_mk : ∀ i : Fin n, (vanishingCon W).mkₐ Trop (r i) = f i := fun i ↦
    Classical.choose_spec (vanishingCon_mkₐ_surjective W (f i))
  have hθr : ∀ (y : W) (i : Fin n),
      Tropical.RatFunc.evalReal y.1 (r i) = MaxTropical.trop ((θ y).1 i : WithBot ℝ) :=
    fun y i ↦ by
      rw [← quotientToFun_mk W (r i) y, hr_mk i, hθ y i]
  have hr_ne : ∀ i : Fin n, r i ≠ 0 := fun i h0 ↦ by
    obtain ⟨y0, hy0⟩ := hW
    have hev := hθr ⟨y0, hy0⟩ i
    rw [h0, map_zero] at hev
    exact trop_coe_ne_zero ((θ ⟨y0, hy0⟩).1 i) hev.symm
  let φ : TropRatFunc n →ₐ[Trop] (vanishingCon W).Quotient :=
    ((vanishingCon W).mkₐ Trop).comp (substRatFunc r hr_ne)
  have hker : vanishingCon V ≤ RingCon.ker φ.toRingHom := by
    intro g₁ g₂ hg
    change ((vanishingCon W).mkₐ Trop) (substRatFunc r hr_ne g₁) =
      ((vanishingCon W).mkₐ Trop) (substRatFunc r hr_ne g₂)
    apply quotientToFun_injective W
    funext y
    rw [quotientToFun_mk, quotientToFun_mk,
      evalReal_substRatFunc r hr_ne θ hθr y g₁,
      evalReal_substRatFunc r hr_ne θ hθr y g₂]
    exact (Tropical.RatFunc.vanishingCon_apply V g₁ g₂).mp hg (θ y).1 (θ y).2
  exact (vanishingCon V).liftₐ φ hker

/-- The factored homomorphism `pullbackHom` commutes with the canonical embedding `quotientToFun`
into the function algebra `W → Trop`. -/
@[simp]
theorem quotientToFun_pullbackHom {n m : ℕ} {V : Set (Fin n → ℝ)} {W : Set (Fin m → ℝ)}
    (hW : W.Nonempty) (f : Fin n → (vanishingCon W).Quotient) (θ : W → V)
    (hθ : ∀ (y : W) (i : Fin n),
      quotientToFun W (f i) y = MaxTropical.trop ((θ y).1 i : WithBot ℝ))
    (q : (vanishingCon V).Quotient) :
    quotientToFun W (pullbackHom hW f θ hθ q) = pullback θ q := by
  obtain ⟨g, rfl⟩ := vanishingCon_mkₐ_surjective V q
  funext y
  change quotientToFun W ((vanishingCon W).mkₐ Trop (substRatFunc _ _ g)) y =
    quotientToFun V ((vanishingCon V).mkₐ Trop g) (θ y)
  rw [quotientToFun_mk, quotientToFun_mk]
  refine evalReal_substRatFunc _ _ θ (fun y' i ↦ ?_) y g
  have hspec := Classical.choose_spec (vanishingCon_mkₐ_surjective W (f i))
  rw [← quotientToFun_mk W _ y', hspec, hθ y' i]

/-- On coordinate generators `X i`, `pullbackHom` recovers the inducing coordinate functions
`f i`. -/
theorem pullbackHom_mk_X {n m : ℕ} {V : Set (Fin n → ℝ)} {W : Set (Fin m → ℝ)}
    (hW : W.Nonempty) (f : Fin n → (vanishingCon W).Quotient) (θ : W → V)
    (hθ : ∀ (y : W) (i : Fin n),
      quotientToFun W (f i) y = MaxTropical.trop ((θ y).1 i : WithBot ℝ))
    (i : Fin n) :
    pullbackHom hW f θ hθ ((vanishingCon V).mkₐ Trop (Tropical.RatFunc.X i)) = f i := by
  apply quotientToFun_injective W
  funext y
  rw [quotientToFun_pullbackHom, pullback_apply, quotientToFun_mk, Tropical.RatFunc.evalReal_X,
    hθ y i]

/-- **Proposition 3.21, part (1)** (`prop3`, `main.tex:863, 875-876`): since `W` is nonempty and
`θ` maps `W` into `V`, `V` is nonempty. -/
theorem prop_3_21_part1 {n m : ℕ} {V : Set (Fin n → ℝ)} {W : Set (Fin m → ℝ)}
    (hW : W.Nonempty) (θ : W → V) : V.Nonempty := by
  obtain ⟨y, hy⟩ := hW
  exact ⟨(θ ⟨y, hy⟩).1, (θ ⟨y, hy⟩).2⟩

/-- **Proposition 3.21, part (2)** (`prop3`, `main.tex:865, 878-887`): the image of `pullback θ`
lies inside the image of the canonical embedding `quotientToFun W`, realized by `pullbackHom`. -/
theorem prop_3_21_part2 {n m : ℕ} {V : Set (Fin n → ℝ)} {W : Set (Fin m → ℝ)}
    (hW : W.Nonempty) (f : Fin n → (vanishingCon W).Quotient) (θ : W → V)
    (hθ : ∀ (y : W) (i : Fin n),
      quotientToFun W (f i) y = MaxTropical.trop ((θ y).1 i : WithBot ℝ)) :
    Set.range (pullback θ) ⊆ Set.range (quotientToFun W) ∧
      ∀ q, quotientToFun W (pullbackHom hW f θ hθ q) = pullback θ q := by
  refine ⟨?_, quotientToFun_pullbackHom hW f θ hθ⟩
  rintro _ ⟨q, rfl⟩
  exact ⟨pullbackHom hW f θ hθ q, quotientToFun_pullbackHom hW f θ hθ q⟩

/-- **Proposition 3.21, part (3)** (`prop3`, `main.tex:867, 889-901`): both quotient algebras are
semifields over `Trop`, and both `pullback θ` and `pullbackHom` are `Trop`-algebra homomorphisms
(preserving tropical addition, tropical multiplication, and `Trop`-scalars). -/
theorem prop_3_21_part3 {n m : ℕ} {V : Set (Fin n → ℝ)} {W : Set (Fin m → ℝ)}
    (hW : W.Nonempty) (f : Fin n → (vanishingCon W).Quotient) (θ : W → V)
    (hθ : ∀ (y : W) (i : Fin n),
      quotientToFun W (f i) y = MaxTropical.trop ((θ y).1 i : WithBot ℝ)) :
    IsSemifieldOverTrop (vanishingCon V).Quotient ∧
      IsSemifieldOverTrop (vanishingCon W).Quotient ∧
      (∀ p q, pullback θ (p + q) = pullback θ p + pullback θ q) ∧
      (∀ p q, pullback θ (p * q) = pullback θ p * pullback θ q) ∧
      (∀ t : Trop, pullback θ (algebraMap Trop _ t) = algebraMap Trop _ t) ∧
      (∀ p q,
        pullbackHom hW f θ hθ (p + q) =
          pullbackHom hW f θ hθ p + pullbackHom hW f θ hθ q) ∧
      (∀ p q,
        pullbackHom hW f θ hθ (p * q) =
          pullbackHom hW f θ hθ p * pullbackHom hW f θ hθ q) ∧
      (∀ t : Trop,
        pullbackHom hW f θ hθ (algebraMap Trop _ t) = algebraMap Trop _ t) :=
  ⟨isSemifieldOverTrop_vanishingCon_of_nonempty (prop_3_21_part1 hW θ),
    isSemifieldOverTrop_vanishingCon_of_nonempty hW,
    fun p q ↦ map_add (pullback θ) p q,
    fun p q ↦ map_mul (pullback θ) p q,
    fun t ↦ AlgHom.commutes (pullback θ) t,
    fun p q ↦ map_add (pullbackHom hW f θ hθ) p q,
    fun p q ↦ map_mul (pullbackHom hW f θ hθ) p q,
    fun t ↦ AlgHom.commutes (pullbackHom hW f θ hθ) t⟩

/-- If `θ : W → V` is surjective (i.e. `Im(θ) ⊇ V`), then `pullback θ` is injective
(`main.tex:869, 903-910`). -/
theorem pullback_injective_of_surjective {n m : ℕ} {V : Set (Fin n → ℝ)} {W : Set (Fin m → ℝ)}
    (θ : W → V) (hsurj : Function.Surjective θ) : Function.Injective (pullback θ) := by
  intro p q hpq
  apply quotientToFun_injective V
  funext x
  obtain ⟨y, rfl⟩ := hsurj x
  exact congrFun hpq y

/-- **Proposition 3.21, part (4)** (`prop3`, `main.tex:869, 903-910`): if `θ : W → V` is
surjective, then `pullback θ` and `pullbackHom` are injective. -/
theorem prop_3_21_part4 {n m : ℕ} {V : Set (Fin n → ℝ)} {W : Set (Fin m → ℝ)}
    (hW : W.Nonempty) (f : Fin n → (vanishingCon W).Quotient) (θ : W → V)
    (hθ : ∀ (y : W) (i : Fin n),
      quotientToFun W (f i) y = MaxTropical.trop ((θ y).1 i : WithBot ℝ))
    (hsurj : Function.Surjective θ) :
    Function.Injective (pullback θ) ∧ Function.Injective (pullbackHom hW f θ hθ) := by
  have hinj := pullback_injective_of_surjective θ hsurj
  refine ⟨hinj, fun p q hpq ↦ hinj ?_⟩
  rw [← quotientToFun_pullbackHom hW f θ hθ p, ← quotientToFun_pullbackHom hW f θ hθ q, hpq]

/-- Under the hypotheses of **Proposition 3.21, part (5)** (`prop3`, `main.tex:871, 912-923`),
the pullback homomorphism `pullbackHom` is a `Trop`-algebra isomorphism
`(vanishingCon V).Quotient ≃ₐ[Trop] (vanishingCon W).Quotient`. -/
noncomputable def pullbackEquiv {n m : ℕ} {V : Set (Fin n → ℝ)} {W : Set (Fin m → ℝ)}
    (hW : W.Nonempty) (f : Fin n → (vanishingCon W).Quotient) (θ : W → V)
    (hθ : ∀ (y : W) (i : Fin n),
      quotientToFun W (f i) y = MaxTropical.trop ((θ y).1 i : WithBot ℝ))
    (e : W ≃ₜ V) (he : (e : W → V) = θ)
    (g : Fin m → (vanishingCon V).Quotient)
    (hg : ∀ (x : V) (j : Fin m),
      quotientToFun V (g j) x = MaxTropical.trop ((e.symm x).1 j : WithBot ℝ)) :
    (vanishingCon V).Quotient ≃ₐ[Trop] (vanishingCon W).Quotient :=
  AlgEquiv.ofAlgHom
    (pullbackHom hW f θ hθ)
    (pullbackHom (prop_3_21_part1 hW θ) g e.symm hg)
    (AlgHom.ext fun q ↦ by
      apply quotientToFun_injective W
      funext y
      simp only [AlgHom.comp_apply, AlgHom.id_apply, quotientToFun_pullbackHom, pullback_apply]
      rw [← he, e.symm_apply_apply])
    (AlgHom.ext fun p ↦ by
      apply quotientToFun_injective V
      funext x
      simp only [AlgHom.comp_apply, AlgHom.id_apply, quotientToFun_pullbackHom, pullback_apply]
      rw [← he, e.apply_symm_apply])

/-- The underlying algebra homomorphism of `pullbackEquiv` is `pullbackHom`. -/
@[simp]
theorem pullbackEquiv_toAlgHom {n m : ℕ} {V : Set (Fin n → ℝ)} {W : Set (Fin m → ℝ)}
    (hW : W.Nonempty) (f : Fin n → (vanishingCon W).Quotient) (θ : W → V)
    (hθ : ∀ (y : W) (i : Fin n),
      quotientToFun W (f i) y = MaxTropical.trop ((θ y).1 i : WithBot ℝ))
    (e : W ≃ₜ V) (he : (e : W → V) = θ)
    (g : Fin m → (vanishingCon V).Quotient)
    (hg : ∀ (x : V) (j : Fin m),
      quotientToFun V (g j) x = MaxTropical.trop ((e.symm x).1 j : WithBot ℝ)) :
    (pullbackEquiv hW f θ hθ e he g hg).toAlgHom = pullbackHom hW f θ hθ := by
  rfl

/-- **Proposition 3.21, part (5)** (`prop3`, `main.tex:871, 912-923`): if `θ` is a homeomorphism
`e : W ≃ₜ V` whose inverse is induced by rational functions `g₁, ..., gₘ` on `V`, then
`pullbackHom` is bijective (giving a `Trop`-algebra isomorphism). -/
theorem prop_3_21_part5 {n m : ℕ} {V : Set (Fin n → ℝ)} {W : Set (Fin m → ℝ)}
    (hW : W.Nonempty) (f : Fin n → (vanishingCon W).Quotient) (θ : W → V)
    (hθ : ∀ (y : W) (i : Fin n),
      quotientToFun W (f i) y = MaxTropical.trop ((θ y).1 i : WithBot ℝ))
    (e : W ≃ₜ V) (he : (e : W → V) = θ)
    (g : Fin m → (vanishingCon V).Quotient)
    (hg : ∀ (x : V) (j : Fin m),
      quotientToFun V (g j) x = MaxTropical.trop ((e.symm x).1 j : WithBot ℝ)) :
    Function.Bijective (pullbackHom hW f θ hθ) :=
  (pullbackEquiv hW f θ hθ e he g hg).bijective

/-- **Proposition 3.21** (`prop3`, `main.tex:856-924`): combined statement of all five parts for
the pullback along `θ : W → V` induced by `f : Fin n → (vanishingCon W).Quotient`. -/
theorem prop_3_21 {n m : ℕ} {V : Set (Fin n → ℝ)} {W : Set (Fin m → ℝ)}
    (hW : W.Nonempty) (f : Fin n → (vanishingCon W).Quotient) (θ : W → V)
    (hθ : ∀ (y : W) (i : Fin n),
      quotientToFun W (f i) y = MaxTropical.trop ((θ y).1 i : WithBot ℝ)) :
    V.Nonempty ∧
      Set.range (pullback θ) ⊆ Set.range (quotientToFun W) ∧
      (∀ q, quotientToFun W (pullbackHom hW f θ hθ q) = pullback θ q) ∧
      IsSemifieldOverTrop (vanishingCon V).Quotient ∧
      IsSemifieldOverTrop (vanishingCon W).Quotient ∧
      (Function.Surjective θ →
        Function.Injective (pullback θ) ∧ Function.Injective (pullbackHom hW f θ hθ)) ∧
      (∀ (e : W ≃ₜ V), (e : W → V) = θ →
        (∃ g : Fin m → (vanishingCon V).Quotient,
          ∀ (x : V) (j : Fin m),
            quotientToFun V (g j) x = MaxTropical.trop ((e.symm x).1 j : WithBot ℝ)) →
        Function.Bijective (pullbackHom hW f θ hθ)) := by
  refine ⟨prop_3_21_part1 hW θ,
    (prop_3_21_part2 hW f θ hθ).1,
    (prop_3_21_part2 hW f θ hθ).2,
    (prop_3_21_part3 hW f θ hθ).1,
    (prop_3_21_part3 hW f θ hθ).2.1,
    fun hsurj ↦ prop_3_21_part4 hW f θ hθ hsurj,
    fun e he ⟨g, hg⟩ ↦ prop_3_21_part5 hW f θ hθ e he g hg⟩

/-! ### Example 3.22: Injectivity without surjectivity (`ex2`, `main.tex:928-951`) -/

/-- The closed interval `V = [0, 1] ⊆ ℝ` in Example 3.22 (`main.tex:931`). -/
def ex2V : Set (Fin 1 → ℝ) := {x | x 0 ∈ Set.Icc (0 : ℝ) 1}

/-- The closed hyperbola arc `W = {(t, 1 / t) | 0 < t ≤ 1} ⊆ ℝ²` in Example 3.22
(`main.tex:931`). -/
def ex2W : Set (Fin 2 → ℝ) := {y | y 0 ∈ Set.Ioc (0 : ℝ) 1 ∧ y 1 = (y 0)⁻¹}

/-- Definitional unfolding of `ex2V`. -/
theorem ex2V_def : ex2V = {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (0 : ℝ) 1} := by rfl

/-- Definitional unfolding of `ex2W`. -/
theorem ex2W_def : ex2W = {y : Fin 2 → ℝ | y 0 ∈ Set.Ioc (0 : ℝ) 1 ∧ y 1 = (y 0)⁻¹} := by rfl

/-- Membership characterization for `ex2V`. -/
@[simp]
theorem mem_ex2V_iff (x : Fin 1 → ℝ) : x ∈ ex2V ↔ x 0 ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- Membership characterization for `ex2W`. -/
@[simp]
theorem mem_ex2W_iff (y : Fin 2 → ℝ) : y ∈ ex2W ↔ y 0 ∈ Set.Ioc (0 : ℝ) 1 ∧ y 1 = (y 0)⁻¹ := by rfl

/-- `ex2V` is closed in `Fin 1 → ℝ` (`main.tex:932`). -/
theorem isClosed_ex2V : IsClosed ex2V :=
  isClosed_Icc.preimage (continuous_apply (0 : Fin 1))

/-- `ex2W` is closed in `Fin 2 → ℝ` (`main.tex:932`). -/
theorem isClosed_ex2W : IsClosed ex2W := by
  have heq : ex2W = {y : Fin 2 → ℝ | y 0 ∈ Set.Icc (0 : ℝ) 1} ∩
      {y : Fin 2 → ℝ | y 0 * y 1 = 1} := by
    ext y
    simp only [mem_ex2W_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_Icc]
    constructor
    · rintro ⟨⟨h0, h1⟩, hy1⟩
      exact ⟨⟨h0.le, h1⟩, by rw [hy1, mul_inv_cancel₀ h0.ne']⟩
    · rintro ⟨⟨h0, h1⟩, hmul⟩
      have hne : y 0 ≠ 0 := fun hz ↦ by simp [hz] at hmul
      have hpos : 0 < y 0 := lt_of_le_of_ne h0 hne.symm
      exact ⟨⟨hpos, h1⟩, eq_inv_of_mul_eq_one_right hmul⟩
  rw [heq]
  exact (isClosed_Icc.preimage (continuous_apply (0 : Fin 2))).inter
    (isClosed_eq ((continuous_apply (0 : Fin 2)).mul (continuous_apply (1 : Fin 2)))
      continuous_const)

/-- `ex2V` is the congruence variety of its vanishing congruence (`main.tex:934`). -/
theorem congruenceVariety_vanishingCon_ex2V :
    congruenceVariety (vanishingCon ex2V) = ex2V :=
  Tropical.RatFunc.congruenceVariety_vanishingCon_of_isClosed isClosed_ex2V

/-- `ex2W` is the congruence variety of its vanishing congruence (`main.tex:934`). -/
theorem congruenceVariety_vanishingCon_ex2W :
    congruenceVariety (vanishingCon ex2W) = ex2W :=
  Tropical.RatFunc.congruenceVariety_vanishingCon_of_isClosed isClosed_ex2W

/-- `ex2W` is nonempty, witnessed by `(1, 1)`. -/
theorem ex2W_nonempty : ex2W.Nonempty :=
  ⟨fun _ ↦ 1, ⟨⟨by norm_num, le_rfl⟩, by norm_num⟩⟩

/-- The projection `θ : ex2W → ex2V`, `(t, 1 / t) ↦ t` in Example 3.22 (`main.tex:935`). -/
def ex2Theta (y : ex2W) : ex2V :=
  ⟨fun _ ↦ y.1 0, Set.Ioc_subset_Icc_self y.2.1⟩

/-- The inducing coordinate function `π_F(Y₁)` on `ex2W` (`main.tex:935`). -/
noncomputable def ex2F : Fin 1 → (vanishingCon ex2W).Quotient :=
  fun _ ↦ (vanishingCon ex2W).mkₐ Trop (Tropical.RatFunc.X 0)

/-- `ex2Theta` is induced by `ex2F` (`main.tex:935`). -/
theorem ex2Theta_spec (y : ex2W) (i : Fin 1) :
    quotientToFun ex2W (ex2F i) y = MaxTropical.trop ((ex2Theta y).1 i : WithBot ℝ) := by
  simp [ex2F, ex2Theta]

/-- The pullback homomorphism `θ* : (vanishingCon ex2V).Quotient →ₐ[Trop]
(vanishingCon ex2W).Quotient` in Example 3.22 (`main.tex:937`). -/
noncomputable def ex2PullbackHom :
    (vanishingCon ex2V).Quotient →ₐ[Trop] (vanishingCon ex2W).Quotient :=
  pullbackHom ex2W_nonempty ex2F ex2Theta ex2Theta_spec

private noncomputable def ex2Pt (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) : ex2W :=
  ⟨fun j : Fin 2 ↦ if j = 0 then t else t⁻¹, by
    simp only [mem_ex2W_iff, ↓reduceIte]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp [h10, ht]⟩

private lemma ex2Theta_ex2Pt (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    (ex2Theta (ex2Pt t ht)).1 = fun _ : Fin 1 ↦ t := by
  funext i
  rfl

private lemma fin_one_eq_const (x : Fin 1 → ℝ) : x = fun _ : Fin 1 ↦ x 0 := by
  funext i
  rw [Fin.eq_zero i]

private lemma evalReal_eq_zero_at_one_iff {f : TropRatFunc 1} :
    Tropical.RatFunc.evalReal (fun _ : Fin 1 ↦ (1 : ℝ)) f = 0 ↔ f = 0 :=
  ⟨fun h ↦ by
    by_contra hf
    exact Tropical.RatFunc.evalReal_ne_zero_of_ne_zero hf _ h,
   fun hf ↦ by simp [hf]⟩

private lemma evalToReal_eq_of_eq_on_Ioc {f g : TropRatFunc 1} (hf : f ≠ 0) (hg : g ≠ 0)
    (heq : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      Tropical.RatFunc.evalToReal f (fun _ ↦ t) = Tropical.RatFunc.evalToReal g (fun _ ↦ t)) :
    Tropical.RatFunc.evalToReal f (fun _ ↦ 0) = Tropical.RatFunc.evalToReal g (fun _ ↦ 0) := by
  by_contra hne
  set ε : ℝ := |Tropical.RatFunc.evalToReal f (fun _ ↦ 0) -
    Tropical.RatFunc.evalToReal g (fun _ ↦ 0)| / 2
  have hε : 0 < ε := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  have hcf : Continuous (fun t : ℝ ↦ Tropical.RatFunc.evalToReal f (fun _ ↦ t)) :=
    (Tropical.RatFunc.continuous_evalToReal hf).comp (continuous_pi fun _ ↦ continuous_id)
  have hcg : Continuous (fun t : ℝ ↦ Tropical.RatFunc.evalToReal g (fun _ ↦ t)) :=
    (Tropical.RatFunc.continuous_evalToReal hg).comp (continuous_pi fun _ ↦ continuous_id)
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuous_iff.mp hcf 0 ε hε
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuous_iff.mp hcg 0 ε hε
  let t : ℝ := min 1 (min δ₁ δ₂ / 2)
  have ht_pos : 0 < t := lt_min zero_lt_one (half_pos (lt_min hδ₁ hδ₂))
  have ht_le : t ≤ 1 := min_le_left _ _
  have ht_lt1 : dist t 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    calc t ≤ min δ₁ δ₂ / 2 := min_le_right _ _
      _ ≤ δ₁ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      _ < δ₁ := half_lt_self hδ₁
  have ht_lt2 : dist t 0 < δ₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    calc t ≤ min δ₁ δ₂ / 2 := min_le_right _ _
      _ ≤ δ₂ / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      _ < δ₂ := half_lt_self hδ₂
  have hf_close := h1 t ht_lt1
  have hg_close := h2 t ht_lt2
  rw [Real.dist_eq] at hf_close hg_close
  have hft : Tropical.RatFunc.evalToReal f (fun _ ↦ t) =
      Tropical.RatFunc.evalToReal g (fun _ ↦ t) := heq t ⟨ht_pos, ht_le⟩
  have htri : |Tropical.RatFunc.evalToReal f (fun _ ↦ 0) -
      Tropical.RatFunc.evalToReal g (fun _ ↦ 0)| < ε + ε := by
    calc |Tropical.RatFunc.evalToReal f (fun _ ↦ 0) -
            Tropical.RatFunc.evalToReal g (fun _ ↦ 0)|
        = |(Tropical.RatFunc.evalToReal f (fun _ ↦ 0) -
            Tropical.RatFunc.evalToReal f (fun _ ↦ t)) +
           (Tropical.RatFunc.evalToReal g (fun _ ↦ t) -
            Tropical.RatFunc.evalToReal g (fun _ ↦ 0))| := by
            rw [hft]; congr 1; ring
      _ ≤ |Tropical.RatFunc.evalToReal f (fun _ ↦ 0) -
            Tropical.RatFunc.evalToReal f (fun _ ↦ t)| +
          |Tropical.RatFunc.evalToReal g (fun _ ↦ t) -
            Tropical.RatFunc.evalToReal g (fun _ ↦ 0)| := abs_add_le _ _
      _ = |Tropical.RatFunc.evalToReal f (fun _ ↦ t) -
            Tropical.RatFunc.evalToReal f (fun _ ↦ 0)| +
          |Tropical.RatFunc.evalToReal g (fun _ ↦ t) -
            Tropical.RatFunc.evalToReal g (fun _ ↦ 0)| := by rw [abs_sub_comm]
      _ < ε + ε := add_lt_add hf_close hg_close
  dsimp only [ε] at htri
  linarith

/-- **Example 3.22** (`ex2`, `main.tex:928-951`):
1. `V = [0, 1]` and `W = {(t, 1 / t) | 0 < t ≤ 1}` are closed congruence varieties;
2. the image of `ex2Theta` is `(0, 1]`, which does not contain `0 ∈ V` (hence `¬ V ⊆ Im(θ)`);
3. `ex2PullbackHom` is nevertheless injective (showing the converse of Proposition 3.21(4) fails);
4. `ex2PullbackHom (π_E(X)) = π_F(Y₁)`;
5. `π_F(Y₂) ∉ Set.range ex2PullbackHom` (showing closedness of `Im(θ)` cannot be dropped in
   Theorem 3.15(5)). -/
theorem example_3_22 :
    (congruenceVariety (vanishingCon ex2V) = ex2V ∧
      congruenceVariety (vanishingCon ex2W) = ex2W) ∧
    (Set.range (Subtype.val ∘ ex2Theta) = {x : Fin 1 → ℝ | x 0 ∈ Set.Ioc (0 : ℝ) 1} ∧
      (fun _ : Fin 1 ↦ (0 : ℝ)) ∈ ex2V ∧
      (fun _ : Fin 1 ↦ (0 : ℝ)) ∉ Set.range (Subtype.val ∘ ex2Theta) ∧
      ¬ ex2V ⊆ Set.range (Subtype.val ∘ ex2Theta)) ∧
    Function.Injective ex2PullbackHom ∧
    ex2PullbackHom ((vanishingCon ex2V).mkₐ Trop (Tropical.RatFunc.X 0)) =
      (vanishingCon ex2W).mkₐ Trop (Tropical.RatFunc.X 0) ∧
    (vanishingCon ex2W).mkₐ Trop (Tropical.RatFunc.X 1) ∉ Set.range ex2PullbackHom := by
  have hrange :
      Set.range (Subtype.val ∘ ex2Theta) = {x : Fin 1 → ℝ | x 0 ∈ Set.Ioc (0 : ℝ) 1} := by
    ext x
    simp only [Set.mem_range, Function.comp_apply, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, rfl⟩
      exact y.2.1
    · intro hx
      refine ⟨ex2Pt (x 0) hx, ?_⟩
      rw [ex2Theta_ex2Pt, ← fin_one_eq_const x]
  have hzero_mem : (fun _ : Fin 1 ↦ (0 : ℝ)) ∈ ex2V := ⟨le_rfl, zero_le_one⟩
  have hzero_notMem : (fun _ : Fin 1 ↦ (0 : ℝ)) ∉ Set.range (Subtype.val ∘ ex2Theta) := by
    rw [hrange]
    simp
  have hnot_sub : ¬ ex2V ⊆ Set.range (Subtype.val ∘ ex2Theta) :=
    fun h ↦ hzero_notMem (h hzero_mem)
  have hinj : Function.Injective ex2PullbackHom := by
    intro p q hpq
    obtain ⟨f, rfl⟩ := vanishingCon_mkₐ_surjective ex2V p
    obtain ⟨g, rfl⟩ := vanishingCon_mkₐ_surjective ex2V q
    have hIoc : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        Tropical.RatFunc.evalReal (fun _ : Fin 1 ↦ t) f =
          Tropical.RatFunc.evalReal (fun _ : Fin 1 ↦ t) g := fun t ht ↦ by
      have hfun := congrFun (congrArg (quotientToFun ex2W) hpq) (ex2Pt t ht)
      simp only [ex2PullbackHom, quotientToFun_pullbackHom, pullback_apply,
        quotientToFun_mk, ex2Theta_ex2Pt] at hfun
      exact hfun
    by_cases hf : f = 0
    · have hg : g = 0 := evalReal_eq_zero_at_one_iff.mp <| by
        rw [← hIoc 1 ⟨zero_lt_one, le_rfl⟩, hf, map_zero]
      rw [hf, hg]
    · have hg : g ≠ 0 := fun hg0 ↦ hf <| evalReal_eq_zero_at_one_iff.mp <| by
        rw [hIoc 1 ⟨zero_lt_one, le_rfl⟩, hg0, map_zero]
      have hIocReal : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
          Tropical.RatFunc.evalToReal f (fun _ ↦ t) =
            Tropical.RatFunc.evalToReal g (fun _ ↦ t) := fun t ht ↦ by
        have htrop :
            MaxTropical.trop (Tropical.RatFunc.evalToReal f (fun _ ↦ t) : WithBot ℝ) =
              MaxTropical.trop (Tropical.RatFunc.evalToReal g (fun _ ↦ t) : WithBot ℝ) := by
          rw [Tropical.RatFunc.trop_evalToReal_of_ne_zero hf,
            Tropical.RatFunc.trop_evalToReal_of_ne_zero hg]
          exact hIoc t ht
        exact WithBot.coe_injective (MaxTropical.trop_injective htrop)
      have hzero_real :
          Tropical.RatFunc.evalToReal f (fun _ ↦ 0) =
            Tropical.RatFunc.evalToReal g (fun _ ↦ 0) :=
        evalToReal_eq_of_eq_on_Ioc hf hg hIocReal
      apply quotientToFun_injective ex2V
      funext x
      rw [quotientToFun_mk, quotientToFun_mk, fin_one_eq_const x.1]
      rcases lt_or_eq_of_le x.2.1 with hpos | h0
      · exact hIoc (x.1 0) ⟨hpos, x.2.2⟩
      · rw [← h0, ← Tropical.RatFunc.trop_evalToReal_of_ne_zero hf,
          ← Tropical.RatFunc.trop_evalToReal_of_ne_zero hg, hzero_real]
  have hX0 :
      ex2PullbackHom ((vanishingCon ex2V).mkₐ Trop (Tropical.RatFunc.X 0)) =
        (vanishingCon ex2W).mkₐ Trop (Tropical.RatFunc.X 0) :=
    pullbackHom_mk_X ex2W_nonempty ex2F ex2Theta ex2Theta_spec 0
  have hX1 : (vanishingCon ex2W).mkₐ Trop (Tropical.RatFunc.X 1) ∉ Set.range ex2PullbackHom := by
    rintro ⟨p, hp⟩
    obtain ⟨f, rfl⟩ := vanishingCon_mkₐ_surjective ex2V p
    have hIoc : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        Tropical.RatFunc.evalReal (fun _ : Fin 1 ↦ t) f =
          MaxTropical.trop ((t⁻¹ : ℝ) : WithBot ℝ) := fun t ht ↦ by
      have hfun := congrFun (congrArg (quotientToFun ex2W) hp) (ex2Pt t ht)
      simp only [ex2PullbackHom, quotientToFun_pullbackHom, pullback_apply,
        quotientToFun_mk, ex2Theta_ex2Pt, Tropical.RatFunc.evalReal_X] at hfun
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simpa [ex2Pt, h10] using hfun
    have hf : f ≠ 0 := fun hf0 ↦ by
      have h1 := hIoc 1 ⟨zero_lt_one, le_rfl⟩
      rw [hf0, map_zero] at h1
      exact trop_coe_ne_zero (1⁻¹ : ℝ) h1.symm
    have hIocReal : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        Tropical.RatFunc.evalToReal f (fun _ ↦ t) = t⁻¹ := fun t ht ↦ by
      have htrop :
          MaxTropical.trop (Tropical.RatFunc.evalToReal f (fun _ ↦ t) : WithBot ℝ) =
            MaxTropical.trop ((t⁻¹ : ℝ) : WithBot ℝ) := by
        rw [Tropical.RatFunc.trop_evalToReal_of_ne_zero hf]
        exact hIoc t ht
      exact WithBot.coe_injective (MaxTropical.trop_injective htrop)
    have hcf : Continuous (fun t : ℝ ↦ Tropical.RatFunc.evalToReal f (fun _ ↦ t)) :=
      (Tropical.RatFunc.continuous_evalToReal hf).comp (continuous_pi fun _ ↦ continuous_id)
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.mp hcf 0 1 zero_lt_one
    set L : ℝ := Tropical.RatFunc.evalToReal f (fun _ ↦ 0)
    set M : ℝ := max 1 (|L| + 2)
    have hM_ge1 : (1 : ℝ) ≤ M := le_max_left _ _
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
    set t : ℝ := min (δ / 2) M⁻¹
    have ht_pos : 0 < t := lt_min (half_pos hδ) (inv_pos.mpr hM_pos)
    have ht_le_invM : t ≤ M⁻¹ := min_le_right _ _
    have ht_le1 : t ≤ 1 := ht_le_invM.trans (inv_le_one_of_one_le₀ hM_ge1)
    have ht_lt_δ : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hclose := hcont t ht_lt_δ
    rw [Real.dist_eq, hIocReal t ⟨ht_pos, ht_le1⟩] at hclose
    have hinv_ge : M ≤ t⁻¹ := by
      rw [← inv_inv M]
      exact inv_anti₀ ht_pos ht_le_invM
    have hM_geL : |L| + 2 ≤ M := le_max_right _ _
    have hL_le : L ≤ |L| := le_abs_self L
    have hupper : t⁻¹ - L < 1 := (le_abs_self _).trans_lt hclose
    linarith
  exact ⟨⟨congruenceVariety_vanishingCon_ex2V, congruenceVariety_vanishingCon_ex2W⟩,
    ⟨hrange, hzero_mem, hzero_notMem, hnot_sub⟩, hinj, hX0, hX1⟩

/-! ### Example 3.23: Homeomorphism without rational inverse (`ex3`, `main.tex:955-966`) -/

/-- The closed interval `V = [0, 2] ⊆ ℝ` in Example 3.23 (`main.tex:958`). -/
def ex3V : Set (Fin 1 → ℝ) := {x | x 0 ∈ Set.Icc (0 : ℝ) 2}

/-- The closed interval `W = [0, 1] ⊆ ℝ` in Example 3.23 (`main.tex:958`). -/
def ex3W : Set (Fin 1 → ℝ) := {y | y 0 ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional unfolding of `ex3V`. -/
theorem ex3V_def : ex3V = {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (0 : ℝ) 2} := by rfl

/-- Definitional unfolding of `ex3W`. -/
theorem ex3W_def : ex3W = {y : Fin 1 → ℝ | y 0 ∈ Set.Icc (0 : ℝ) 1} := by rfl

/-- Membership characterization for `ex3V`. -/
@[simp]
theorem mem_ex3V_iff (x : Fin 1 → ℝ) : x ∈ ex3V ↔ x 0 ∈ Set.Icc (0 : ℝ) 2 := by rfl

/-- Membership characterization for `ex3W`. -/
@[simp]
theorem mem_ex3W_iff (y : Fin 1 → ℝ) : y ∈ ex3W ↔ y 0 ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- `ex3W` is nonempty, witnessed by `0`. -/
theorem ex3W_nonempty : ex3W.Nonempty :=
  ⟨fun _ ↦ 0, ⟨le_rfl, zero_le_one⟩⟩

/-- The homeomorphism `θ : ex3W ≃ₜ ex3V`, `y ↦ 2 * y` in Example 3.23 (`main.tex:960-961`). -/
noncomputable def ex3Homeomorph : ex3W ≃ₜ ex3V where
  toFun y := ⟨fun _ ↦ 2 * y.1 0, ⟨by linarith [y.2.1], by linarith [y.2.2]⟩⟩
  invFun x := ⟨fun _ ↦ x.1 0 / 2, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩
  left_inv y := by
    ext i
    rw [Fin.eq_zero i]
    dsimp only
    ring
  right_inv x := by
    ext i
    rw [Fin.eq_zero i]
    dsimp only
    ring
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun _ ↦ ?_) _
    exact continuous_const.mul ((continuous_apply (0 : Fin 1)).comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun _ ↦ ?_) _
    exact ((continuous_apply (0 : Fin 1)).comp continuous_subtype_val).div_const 2

/-- The inducing tropical rational function `π_{E(W)}(Y ^ 2)` in Example 3.23 (`main.tex:960`). -/
noncomputable def ex3F : Fin 1 → (vanishingCon ex3W).Quotient :=
  fun _ ↦ (vanishingCon ex3W).mkₐ Trop (Tropical.RatFunc.X 0 ^ 2)

/-- `ex3Homeomorph` is induced by `ex3F` (`main.tex:960`). -/
theorem ex3Homeomorph_spec (y : ex3W) (i : Fin 1) :
    quotientToFun ex3W (ex3F i) y = MaxTropical.trop ((ex3Homeomorph y).1 i : WithBot ℝ) := by
  rw [ex3F, quotientToFun_mk, map_pow, Tropical.RatFunc.evalReal_X, sq]
  change MaxTropical.trop (y.1 0 : WithBot ℝ) * MaxTropical.trop (y.1 0 : WithBot ℝ) =
    MaxTropical.trop ((2 * y.1 0 : ℝ) : WithBot ℝ)
  refine MaxTropical.untrop_injective ?_
  simp only [MaxTropical.untrop_mul, MaxTropical.untrop_trop, ← WithBot.coe_add]
  congr 1
  ring

/-- The pullback homomorphism `θ* : (vanishingCon ex3V).Quotient →ₐ[Trop]
(vanishingCon ex3W).Quotient` in Example 3.23 (`main.tex:960`). -/
noncomputable def ex3PullbackHom :
    (vanishingCon ex3V).Quotient →ₐ[Trop] (vanishingCon ex3W).Quotient :=
  pullbackHom ex3W_nonempty ex3F ex3Homeomorph ex3Homeomorph_spec

/-- **Example 3.23** (`ex3`, `main.tex:955-966`):
1. `ex3Homeomorph : ex3W ≃ₜ ex3V` is a homeomorphism induced by `π_{E(W)}(Y ^ 2)`;
2. there exists no element `g ∈ (vanishingCon ex3V).Quotient` inducing `ex3Homeomorph.symm`
   (since every nonzero univariate tropical rational function has integer right slope on `[0, 2)`,
   whereas `t ↦ t / 2` has slope `1 / 2 ∉ ℤ`);
3. `π_{E(W)}(Y) ∉ Set.range ex3PullbackHom`, hence `ex3PullbackHom` is not surjective (showing
   the rational-inverse hypothesis cannot be dropped in Proposition 3.21(5)). -/
theorem example_3_23 :
    (∀ (y : ex3W) (i : Fin 1),
      quotientToFun ex3W (ex3F i) y = MaxTropical.trop ((ex3Homeomorph y).1 i : WithBot ℝ)) ∧
    (¬ ∃ g : (vanishingCon ex3V).Quotient,
      ∀ x : ex3V,
        quotientToFun ex3V g x = MaxTropical.trop ((ex3Homeomorph.symm x).1 0 : WithBot ℝ)) ∧
    (vanishingCon ex3W).mkₐ Trop (Tropical.RatFunc.X 0) ∉ Set.range ex3PullbackHom ∧
    ¬ Function.Surjective ex3PullbackHom := by
  have hno_inv :
      ¬ ∃ g : (vanishingCon ex3V).Quotient,
        ∀ x : ex3V,
          quotientToFun ex3V g x = MaxTropical.trop ((ex3Homeomorph.symm x).1 0 : WithBot ℝ) := by
    rintro ⟨g, hg⟩
    obtain ⟨f, rfl⟩ := vanishingCon_mkₐ_surjective ex3V g
    have hIcc : ∀ t ∈ Set.Icc (0 : ℝ) 2,
        Tropical.RatFunc.evalReal (fun _ : Fin 1 ↦ t) f =
          MaxTropical.trop ((t / 2 : ℝ) : WithBot ℝ) := fun t ht ↦ by
      simpa [ex3Homeomorph] using hg ⟨fun _ ↦ t, ht⟩
    have hf : f ≠ 0 := fun hf0 ↦ by
      have h0 := hIcc 0 ⟨le_rfl, by norm_num⟩
      rw [hf0, map_zero] at h0
      exact trop_coe_ne_zero (0 / 2 : ℝ) h0.symm
    have hIccReal : ∀ t ∈ Set.Icc (0 : ℝ) 2,
        Tropical.RatFunc.evalToReal f (fun _ ↦ t) = (1 / 2 : ℝ) * t + 0 := fun t ht ↦ by
      have htrop :
          MaxTropical.trop (Tropical.RatFunc.evalToReal f (fun _ ↦ t) : WithBot ℝ) =
            MaxTropical.trop ((t / 2 : ℝ) : WithBot ℝ) := by
        rw [Tropical.RatFunc.trop_evalToReal_of_ne_zero hf]
        exact hIcc t ht
      have hval : Tropical.RatFunc.evalToReal f (fun _ ↦ t) = t / 2 :=
        WithBot.coe_injective (MaxTropical.trop_injective htrop)
      linarith
    have hslope_int :=
      (Tropical.RatFunc.isPiecewiseAffineOnIcc_evalToReal_fin_one hf 0 2).2 0
        ⟨le_rfl, by norm_num⟩
    have hslope_half :
        MetricGraph.rightSlopeOnIcc 0 2 (fun s ↦ Tropical.RatFunc.evalToReal f (fun _ ↦ s)) 0 =
          (1 / 2 : ℝ) :=
      MetricGraph.rightSlopeOnIcc_eq_of_eq_mul_add le_rfl le_rfl le_rfl (by norm_num) hIccReal
    rw [hslope_half] at hslope_int
    obtain ⟨k, hk⟩ := hslope_int
    have h2k : (2 * k : ℤ) = 1 := by
      have hreal : ((2 * k : ℤ) : ℝ) = (1 : ℝ) := by
        push_cast
        linarith
      exact_mod_cast hreal
    omega
  have hnot_range :
      (vanishingCon ex3W).mkₐ Trop (Tropical.RatFunc.X 0) ∉ Set.range ex3PullbackHom := by
    rintro ⟨g, hg⟩
    apply hno_inv
    refine ⟨g, fun x ↦ ?_⟩
    have hy := congrFun (congrArg (quotientToFun ex3W) hg) (ex3Homeomorph.symm x)
    simp only [ex3PullbackHom, quotientToFun_pullbackHom, pullback_apply,
      Homeomorph.apply_symm_apply, quotientToFun_mk, Tropical.RatFunc.evalReal_X] at hy
    exact hy
  have hnot_surj : ¬ Function.Surjective ex3PullbackHom := fun hsurj ↦
    hnot_range (hsurj ((vanishingCon ex3W).mkₐ Trop (Tropical.RatFunc.X 0)))
  exact ⟨ex3Homeomorph_spec, hno_inv, hnot_range, hnot_surj⟩

end Papers.arxiv_2305_04204

end
