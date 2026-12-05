module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Flaminio, Sara Ugolini, "Encoding
   de Finetti's coherence within Lukasiewicz logic and MV-algebras", arXiv:2303.06963,
   https://arxiv.org/abs/2303.06963. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06963.CoherentSetCharacterization

/-!
# Section 5.1–5.2: Coherent MV-Algebras, Projectivity, JEP, and Completeness

Formalizes the remainder of Section 5 of Flaminio and Ugolini (*Encoding de Finetti's coherence
within Łukasiewicz logic and MV-algebras*, `arXiv:2303.06963`):
- Coherent MV-algebras `IsCoherentMV`, coherence of finitely generated free MV-algebras
  (`freeMV_isCoherentMV`), and realization via duplicate-free event lists
  (`isCoherentMV_iff_exists_events`).
- Induced coherent books (`remHomoCohe`), projectivity and free retractions of coherent MV-algebras
  (`corProjProp`), `k`-variable normal-form event tuples (`corNtoK`), and the joint embedding
  property (`jepCoherentMV`).
- Canonical coherent valuations `coherentCanonicalVal`, `IsCoherentValuation`, semantic consequence
  `modelsCoMV`, and algebraic completeness `thmCoMVComp` of `coMV` for `FP(Ł, Ł)`.

## Main declarations

- `Papers.arxiv_2303_06963.IsCoherentMV`
- `Papers.arxiv_2303_06963.freeMV_isCoherentMV`
- `Papers.arxiv_2303_06963.isCoherentMV_iff_exists_events`
- `Papers.arxiv_2303_06963.remHomoCohe`
- `Papers.arxiv_2303_06963.corProjProp`
- `Papers.arxiv_2303_06963.corNtoK`
- `Papers.arxiv_2303_06963.jepCoherentMV`
- `Papers.arxiv_2303_06963.coherentCanonicalVal`
- `Papers.arxiv_2303_06963.IsCoherentValuation`
- `Papers.arxiv_2303_06963.modelsCoMV`
- `Papers.arxiv_2303_06963.thmCoMVComp`

## Source correspondence

- Definition 5.4 (, `main.tex:888-893`) — `IsCoherentMV`, `freeMV_isCoherentMV`
- Remark 5.5 (, `main.tex:899-901`) — `isCoherentMV_iff_exists_events`,
  `remHomoCohe`
- Corollary 5.6 (, `main.tex:909-911`) — `corProjProp`
- Corollary 5.7 (, `main.tex:918-920`) — `corNtoK`
- Proposition 5.8 (, `main.tex:925-936`) — `jepCoherentMV`
- Notation 5.9 (, `main.tex:957-965`) — `coherentCanonicalVal`
- Definition 5.10 (`main.tex:968-970`) — `IsCoherentValuation`
- Definition 5.11 (`main.tex:973-977`) — `modelsCoMV`
- Theorem 5.12 (, `main.tex:979-990`) — `thmCoMVComp`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_06963

section CoherentMVAlgebrasSection

open McNaughton

universe u v

/-- An MV-algebra `A` is coherent if it is isomorphic to `Free(k) / C` for some coherent set
`C ⊆ [0, 1]^k`. -/
def IsCoherentMV (A : Type u) [MVAlgebra A] : Prop :=
  ∃ (k : ℕ) (C : Set (Fin k → unitInterval)),
    IsCoherentSetCube C ∧ Nonempty (MVEquiv A (freeQuotient k C))

/-- Definitional unfolding of `IsCoherentMV`. -/
theorem isCoherentMV_def (A : Type u) [MVAlgebra A] :
    IsCoherentMV A = ∃ (k : ℕ) (C : Set (Fin k → unitInterval)),
      IsCoherentSetCube C ∧ Nonempty (MVEquiv A (freeQuotient k C)) := rfl

/-- Coherence of MV-algebras is preserved along MV-isomorphisms. -/
theorem IsCoherentMV.of_mvEquiv {A : Type u} {B : Type v} [MVAlgebra A] [MVAlgebra B]
    (hA : IsCoherentMV A) (e : MVEquiv A B) : IsCoherentMV B := by
  obtain ⟨k, C, hC, ⟨eA⟩⟩ := hA; exact ⟨k, C, hC, ⟨e.symm.trans eA⟩⟩

/-- Isomorphic MV-algebras are simultaneously coherent. -/
theorem isCoherentMV_congr {A : Type u} {B : Type v} [MVAlgebra A] [MVAlgebra B]
    (e : MVEquiv A B) : IsCoherentMV A ↔ IsCoherentMV B :=
  ⟨fun h ↦ h.of_mvEquiv e, fun h ↦ h.of_mvEquiv e.symm⟩

/-- Every quotient `freeQuotient k (coherentSetCube f)` is a coherent MV-algebra. -/
theorem isCoherentMV_freeQuotient {n k : ℕ} (f : Fin k → MVAlgebra.FreeMVAlgebra (Fin n)) :
    IsCoherentMV (freeQuotient k (coherentSetCube f)) :=
  ⟨k, coherentSetCube f, ⟨n, f, rfl⟩, ⟨MVEquiv.refl _⟩⟩

/-- Every quotient `freeQuotient es.length (eventsCoherentSetCube es)` is a coherent MV-algebra. -/
theorem isCoherentMV_eventsQuotient (es : List EventForm) :
    IsCoherentMV (freeQuotient es.length (eventsCoherentSetCube es)) :=
  ⟨es.length, eventsCoherentSetCube es,
    isCoherentSetCube_eventsCoherentSetCube es, ⟨MVEquiv.refl _⟩⟩

/-- Every finitely generated free MV-algebra `Free(Fin k)` is coherent. -/
theorem freeMV_isCoherentMV (k : ℕ) : IsCoherentMV (MVAlgebra.FreeMVAlgebra (Fin k)) := by
  have hC : coherentSetCube
      (MVAlgebra.FreeMVAlgebra.var : Fin k → MVAlgebra.FreeMVAlgebra (Fin k)) = Set.univ := by
    ext β; simp only [Set.mem_univ, iff_true, mem_coherentSetCube_iff]
    refine subset_convexHull ℝ _ ⟨β, funext fun i ↦ ?_⟩
    change ((MVAlgebra.FreeMVAlgebra.evalCube (MVAlgebra.FreeMVAlgebra.var i) β :
      unitInterval) : ℝ) = (β i : ℝ)
    rw [MVAlgebra.FreeMVAlgebra.evalCube_var]
  have heq : MVEquiv (MVAlgebra.FreeMVAlgebra (Fin k)) (freeQuotient k Set.univ) := by
    let π := MVHom.id (MVAlgebra.FreeMVAlgebra (Fin k))
    refine (MVAlgebra.FreeMVAlgebra.quotientEquivOfSurjective π Function.surjective_id ?_).symm
    rw [MVAlgebra.FreeMVAlgebra.polyFilter_univ]; ext f; simp [π, MVAlgebra.Filter.mem_bot]
  exact ⟨k, Set.univ, ⟨k, MVAlgebra.FreeMVAlgebra.var, hC.symm⟩, ⟨heq⟩⟩

/-- Every coherent MV-algebra is isomorphic to `Free(ℰ)/𝒞_ℰ` for a duplicate-free finite list of
events `es : List EventForm`. -/
theorem isCoherentMV_iff_exists_events (A : Type u) [MVAlgebra A] :
    IsCoherentMV A ↔ ∃ es : List EventForm, es.Nodup ∧
      Nonempty (MVEquiv A (freeQuotient es.length (eventsCoherentSetCube es))) := by
  constructor
  · rintro ⟨k, C, ⟨n, f, rfl⟩, ⟨e⟩⟩
    obtain ⟨es, hnd, ⟨e'⟩⟩ := exists_events_nodup_mvEquiv f; exact ⟨es, hnd, ⟨e.trans e'⟩⟩
  · rintro ⟨es, _, ⟨e⟩⟩
    exact ⟨es.length, eventsCoherentSetCube es, isCoherentSetCube_eventsCoherentSetCube es, ⟨e⟩⟩

/-- For every coherent MV-algebra `A`, there exists a tuple of events `f : Fin k → Free(n)` and an
isomorphism `lam : Free(k)/𝒞_f ≃_MV A` such that every homomorphism `h : A → [0, 1]` induces a
coherent book on `f`. -/
theorem remHomoCohe {A : Type u} [MVAlgebra A] (hA : IsCoherentMV A) :
    ∃ (n k : ℕ) (f : Fin k → MVAlgebra.FreeMVAlgebra (Fin n))
      (lam : MVEquiv (freeQuotient k (coherentSetCube f)) A),
      ∀ h : MVHom A unitInterval, IsCoherentBook f fun i ↦
        h (lam ((MVAlgebra.FreeMVAlgebra.polyFilter (coherentSetCube f)).quotientMk
          (MVAlgebra.FreeMVAlgebra.var i))) := by
  obtain ⟨k, _, ⟨n, f, rfl⟩, ⟨e⟩⟩ := hA
  exact ⟨n, k, f, e.symm, fun h ↦ (propoHomoCohe f (h.comp e.symm.toMVHom)).2⟩

private lemma cubeToReal_coherentSetCube {n k : ℕ}
    (f : Fin k → MVAlgebra.FreeMVAlgebra (Fin n)) :
    cubeToReal (coherentSetCube f) = coherentSet f := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro hy
    exact ⟨unitCubeEquiv.symm ⟨y, (isRationalPolytope_imagePolytope f).subset_unitCube hy⟩,
      by simpa [mem_coherentSetCube_iff] using hy, rfl⟩

/-- Every coherent MV-algebra is projective in the variety of MV-algebras, and in particular is a
retract of a finitely generated free MV-algebra. -/
theorem corProjProp {A : Type u} [MVAlgebra A] (hA : IsCoherentMV A) :
    MVAlgebra.IsProjectiveMV A ∧
      ∃ (k : ℕ) (i : MVHom A (MVAlgebra.FreeMVAlgebra (Fin k)))
        (j : MVHom (MVAlgebra.FreeMVAlgebra (Fin k)) A), j.comp i = MVHom.id A := by
  obtain ⟨k, _, ⟨n, f, rfl⟩, ⟨e⟩⟩ := hA
  obtain ⟨hpoly, ⟨p, hp, hpBool⟩⟩ := isRationalPolytopeCube_coherentSetCube f
  have hconv : Convex ℝ (cubeToReal (coherentSetCube f)) :=
    (cubeToReal_coherentSetCube f).symm ▸ (isRationalPolytope_imagePolytope f).convex
  have hproj_q : MVAlgebra.IsProjectiveMV (freeQuotient k (coherentSetCube f)) :=
    thmCabMund2 hpoly.isRationalPolyhedronCube hp hpBool
      (hconv.starConvex (mem_cubeToReal_iff.mpr hp))
  have hproj_A : MVAlgebra.IsProjectiveMV A := (MVAlgebra.isProjectiveMV_congr e).mpr hproj_q
  let j : MVHom (MVAlgebra.FreeMVAlgebra (Fin k)) A :=
    e.symm.toMVHom.comp (MVAlgebra.FreeMVAlgebra.polyFilter (coherentSetCube f)).quotientMkHom
  have hj : Function.Surjective j := e.symm.surjective.comp
    (MVAlgebra.FreeMVAlgebra.polyFilter (coherentSetCube f)).quotientMkHom_surjective
  obtain ⟨i, hji⟩ := hproj_A.lift_univ (MVHom.id A) j hj
  exact ⟨hproj_A, k, i, j, hji⟩

/-- For every `k`-tuple of events `f : Fin k → Free(n)`, there exists a `k`-tuple
`f' : Fin k → Free(k)` in `k` variables whose truth-value range on `[0, 1]^k` is convex and equals
`coherentSet f`. -/
theorem corNtoK {n k : ℕ} (f : Fin k → MVAlgebra.FreeMVAlgebra (Fin n)) :
    ∃ f' : Fin k → MVAlgebra.FreeMVAlgebra (Fin k),
      Convex ℝ (Set.range (tupleEvalCube f')) ∧ Set.range (tupleEvalCube f') = coherentSet f := by
  have himg := cubeToReal_coherentSetCube f
  have hret := (propZRet_coherent_iff_isZRetract
    (isRationalPolytopeCube_coherentSetCube f).1.isClosed
    (himg ▸ (isRationalPolytope_imagePolytope f).convex)).mp ⟨n, f, rfl⟩
  obtain ⟨η, -, hrange⟩ := (isZRetract_iff _).mp hret
  choose f' hf' using fun i : Fin k ↦
    MVAlgebra.FreeMVAlgebra.toMcNaughtonFun_surjective k (η.coords i)
  have hset : Set.range (tupleEvalCube f') = coherentSet f := by
    rw [← himg, ← hrange]; ext y; constructor
    · rintro ⟨x, rfl⟩; refine ⟨η x, ⟨x, rfl⟩, funext fun i ↦ ?_⟩
      change (((η x i : unitInterval) : ℝ)) =
        ((MVAlgebra.FreeMVAlgebra.evalCube (f' i) x : unitInterval) : ℝ)
      rw [← MVAlgebra.FreeMVAlgebra.toMcNaughtonFun_apply, hf' i]; rfl
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; refine ⟨x, funext fun i ↦ ?_⟩
      change ((MVAlgebra.FreeMVAlgebra.evalCube (f' i) x : unitInterval) : ℝ) =
        (((η x i : unitInterval) : ℝ))
      rw [← MVAlgebra.FreeMVAlgebra.toMcNaughtonFun_apply, hf' i]; rfl
  exact ⟨f', hset ▸ (isRationalPolytope_imagePolytope f).convex, hset⟩

/-- Compatibility of `FreeMVAlgebra.evalCube` with variable reindexing `FreeMVAlgebra.map`. -/
theorem evalCube_map {a b : ℕ} (ι : Fin a → Fin b)
    (g : MVAlgebra.FreeMVAlgebra (Fin a)) (v : Fin b → unitInterval) :
    MVAlgebra.FreeMVAlgebra.evalCube (MVAlgebra.FreeMVAlgebra.map ι g) v =
      MVAlgebra.FreeMVAlgebra.evalCube g (v ∘ ι) := by
  have hcomp : (MVAlgebra.FreeMVAlgebra.lift v).comp (MVAlgebra.FreeMVAlgebra.map ι) =
      MVAlgebra.FreeMVAlgebra.lift (v ∘ ι) :=
    MVAlgebra.FreeMVAlgebra.ext_hom fun j ↦ by simp
  exact DFunLike.congr_fun hcomp g

/-- The class of coherent MV-algebras has the joint embedding property. -/
theorem jepCoherentMV {A : Type u} {B : Type v} [MVAlgebra A] [MVAlgebra B]
    (hA : IsCoherentMV A) (hB : IsCoherentMV B) :
    ∃ (k : ℕ) (P : Set (Fin k → unitInterval)), IsCoherentSetCube P ∧
      ∃ (h₁ : MVHom A (freeQuotient k P)) (h₂ : MVHom B (freeQuotient k P)),
        Function.Injective h₁ ∧ Function.Injective h₂ := by
  obtain ⟨k₁, _, ⟨n₁, f₁, rfl⟩, ⟨e₁⟩⟩ := hA
  obtain ⟨k₂, _, ⟨n₂, f₂, rfl⟩, ⟨e₂⟩⟩ := hB
  let f₃ : Fin (k₁ + k₂) → MVAlgebra.FreeMVAlgebra (Fin (n₁ + n₂)) :=
    Fin.addCases (fun i ↦ MVAlgebra.FreeMVAlgebra.map (Fin.castAdd n₂) (f₁ i))
      (fun j ↦ MVAlgebra.FreeMVAlgebra.map (Fin.natAdd n₁) (f₂ j))
  let P₁ := coherentSetCube f₁
  let P₂ := coherentSetCube f₂
  let P₃ := coherentSetCube f₃
  have hf₃_left : f₃ ∘ Fin.castAdd k₂ =
      fun i ↦ MVAlgebra.FreeMVAlgebra.map (Fin.castAdd n₂) (f₁ i) :=
    funext fun i ↦ by dsimp only [Function.comp_apply, f₃]; exact Fin.addCases_left i
  have hf₃_right : f₃ ∘ Fin.natAdd k₁ =
      fun j ↦ MVAlgebra.FreeMVAlgebra.map (Fin.natAdd n₁) (f₂ j) :=
    funext fun j ↦ by dsimp only [Function.comp_apply, f₃]; exact Fin.addCases_right j
  have hsurj₁ : (fun β : Fin (k₁ + k₂) → unitInterval ↦ β ∘ Fin.castAdd k₂) '' P₃ = P₁ := by
    have hmap : Set.range (tupleEvalCube (f₃ ∘ Fin.castAdd k₂)) = Set.range (tupleEvalCube f₁) := by
      ext y; constructor
      · rintro ⟨v, rfl⟩; refine ⟨v ∘ Fin.castAdd n₂, funext fun i ↦ ?_⟩
        change ((MVAlgebra.FreeMVAlgebra.evalCube (f₁ i) (v ∘ Fin.castAdd n₂) :
          unitInterval) : ℝ) = ((MVAlgebra.FreeMVAlgebra.evalCube ((f₃ ∘ Fin.castAdd k₂) i) v :
          unitInterval) : ℝ)
        rw [hf₃_left]; exact congrArg Subtype.val (evalCube_map (Fin.castAdd n₂) (f₁ i) v).symm
      · rintro ⟨v, rfl⟩; refine ⟨Fin.addCases v (fun _ ↦ MVAlgebra.mvZero), funext fun i ↦ ?_⟩
        change ((MVAlgebra.FreeMVAlgebra.evalCube ((f₃ ∘ Fin.castAdd k₂) i)
          (Fin.addCases v (fun _ ↦ MVAlgebra.mvZero)) : unitInterval) : ℝ) = _
        rw [hf₃_left]; dsimp only
        rw [evalCube_map (Fin.castAdd n₂) (f₁ i)]
        have hw : (Fin.addCases v (fun _ ↦ MVAlgebra.mvZero)) ∘ Fin.castAdd n₂ = v :=
          funext fun j ↦ by dsimp only [Function.comp_apply]; exact Fin.addCases_left j
        rw [hw]; rfl
    have hco : coherentSetCube (f₃ ∘ Fin.castAdd k₂) = P₁ := by
      ext β
      change (fun i ↦ (β i : ℝ)) ∈ convexHull ℝ (Set.range (tupleEvalCube (f₃ ∘ Fin.castAdd k₂))) ↔
        (fun i ↦ (β i : ℝ)) ∈ convexHull ℝ (Set.range (tupleEvalCube f₁))
      rw [hmap]
    rw [← hco]; exact propRestrictC_cube f₃ (Fin.castAdd k₂)
  have hsurj₂ : (fun β : Fin (k₁ + k₂) → unitInterval ↦ β ∘ Fin.natAdd k₁) '' P₃ = P₂ := by
    have hmap : Set.range (tupleEvalCube (f₃ ∘ Fin.natAdd k₁)) = Set.range (tupleEvalCube f₂) := by
      ext y; constructor
      · rintro ⟨v, rfl⟩; refine ⟨v ∘ Fin.natAdd n₁, funext fun j ↦ ?_⟩
        change ((MVAlgebra.FreeMVAlgebra.evalCube (f₂ j) (v ∘ Fin.natAdd n₁) :
          unitInterval) : ℝ) = ((MVAlgebra.FreeMVAlgebra.evalCube ((f₃ ∘ Fin.natAdd k₁) j) v :
          unitInterval) : ℝ)
        rw [hf₃_right]; exact congrArg Subtype.val (evalCube_map (Fin.natAdd n₁) (f₂ j) v).symm
      · rintro ⟨v, rfl⟩; refine ⟨Fin.addCases (fun _ ↦ MVAlgebra.mvZero) v, funext fun j ↦ ?_⟩
        change ((MVAlgebra.FreeMVAlgebra.evalCube ((f₃ ∘ Fin.natAdd k₁) j)
          (Fin.addCases (fun _ ↦ MVAlgebra.mvZero) v) : unitInterval) : ℝ) = _
        rw [hf₃_right]; dsimp only
        rw [evalCube_map (Fin.natAdd n₁) (f₂ j)]
        have hw : (Fin.addCases (fun _ ↦ MVAlgebra.mvZero) v) ∘ Fin.natAdd n₁ = v :=
          funext fun i ↦ by dsimp only [Function.comp_apply]; exact Fin.addCases_right i
        rw [hw]; rfl
    have hco : coherentSetCube (f₃ ∘ Fin.natAdd k₁) = P₂ := by
      ext β
      change (fun i ↦ (β i : ℝ)) ∈ convexHull ℝ (Set.range (tupleEvalCube (f₃ ∘ Fin.natAdd k₁))) ↔
        (fun i ↦ (β i : ℝ)) ∈ convexHull ℝ (Set.range (tupleEvalCube f₂))
      rw [hmap]
    rw [← hco]; exact propRestrictC_cube f₃ (Fin.natAdd k₁)
  let mkEmbed {m : ℕ} {Pm : Set (Fin m → unitInterval)} (ι : Fin m → Fin (k₁ + k₂))
      (hsurj : (fun β : Fin (k₁ + k₂) → unitInterval ↦ β ∘ ι) '' P₃ = Pm) :
      {h : MVHom (freeQuotient m Pm) (freeQuotient (k₁ + k₂) P₃) // Function.Injective h} :=
    let ψ : MVHom (MVAlgebra.FreeMVAlgebra (Fin m)) (freeQuotient (k₁ + k₂) P₃) :=
      (MVAlgebra.FreeMVAlgebra.polyFilter P₃).quotientMkHom.comp (MVAlgebra.FreeMVAlgebra.map ι)
    have hcok : MVAlgebra.FreeMVAlgebra.polyFilter Pm ≤ MVAlgebra.Filter.coker ψ := by
      intro g hg
      rw [MVAlgebra.Filter.mem_coker, MVHom.comp_apply, MVAlgebra.Filter.quotientMkHom_apply,
        (MVAlgebra.FreeMVAlgebra.polyFilter P₃).quotientMk_eq_one_iff,
        MVAlgebra.FreeMVAlgebra.mem_polyFilter_iff]
      intro β hβ
      rw [MVAlgebra.FreeMVAlgebra.mem_oneset_iff, evalCube_map]
      exact hg (hsurj ▸ ⟨β, hβ, rfl⟩)
    ⟨(MVAlgebra.FreeMVAlgebra.polyFilter Pm).quotientLift ψ hcok, fun q₁ q₂ hq ↦ by
      induction q₁ using MVAlgebra.Filter.quotient_induction_on with | _ g₁ =>
      induction q₂ using MVAlgebra.Filter.quotient_induction_on with | _ g₂ =>
      have hq' : (MVAlgebra.FreeMVAlgebra.polyFilter P₃).quotientMk
          (MVAlgebra.FreeMVAlgebra.map ι g₁) =
          (MVAlgebra.FreeMVAlgebra.polyFilter P₃).quotientMk
            (MVAlgebra.FreeMVAlgebra.map ι g₂) := hq
      rw [MVAlgebra.Filter.quotientMk_eq_iff, MVAlgebra.FreeMVAlgebra.mem_polyFilter_iff,
        MVAlgebra.FreeMVAlgebra.mem_polyFilter_iff] at hq'
      rw [MVAlgebra.Filter.quotientMk_eq_iff, MVAlgebra.FreeMVAlgebra.mem_polyFilter_iff,
        MVAlgebra.FreeMVAlgebra.mem_polyFilter_iff]
      have hev (g₁ g₂ : MVAlgebra.FreeMVAlgebra (Fin m))
          (h12 : ∀ β ∈ P₃, MVAlgebra.FreeMVAlgebra.evalCube
            (MVAlgebra.mvImp (MVAlgebra.FreeMVAlgebra.map ι g₁)
              (MVAlgebra.FreeMVAlgebra.map ι g₂)) β = MVAlgebra.mvOne) :
          ∀ γ ∈ Pm, MVAlgebra.FreeMVAlgebra.evalCube (MVAlgebra.mvImp g₁ g₂) γ =
            MVAlgebra.mvOne := by
        intro γ hγ; rw [← hsurj] at hγ; obtain ⟨β, hβ, rfl⟩ := hγ
        have hb := h12 β hβ
        rw [MVAlgebra.FreeMVAlgebra.evalCube_def, MVAlgebra.FreeMVAlgebra.eval_mvImp,
          ← MVAlgebra.FreeMVAlgebra.evalCube_def, ← MVAlgebra.FreeMVAlgebra.evalCube_def,
          evalCube_map, evalCube_map] at hb
        rw [MVAlgebra.FreeMVAlgebra.evalCube_def, MVAlgebra.FreeMVAlgebra.eval_mvImp,
          ← MVAlgebra.FreeMVAlgebra.evalCube_def, ← MVAlgebra.FreeMVAlgebra.evalCube_def]
        exact hb
      exact ⟨hev g₁ g₂ fun β hβ ↦ hq'.1 hβ, hev g₂ g₁ fun β hβ ↦ hq'.2 hβ⟩⟩
  let emp₁ := mkEmbed (Fin.castAdd k₂) hsurj₁
  let emp₂ := mkEmbed (Fin.natAdd k₁) hsurj₂
  refine ⟨k₁ + k₂, P₃, ⟨n₁ + n₂, f₃, rfl⟩, emp₁.1.comp e₁.toMVHom, emp₂.1.comp e₂.toMVHom,
    emp₁.2.comp e₁.injective, emp₂.2.comp e₂.injective⟩

end CoherentMVAlgebrasSection

section AlgebraicSemanticsFPL

universe u

/-- Canonical valuation `v_ℰ : MVTerm (Fin es.length) → Free(ℰ)/𝒞_ℰ` sending `var i ↦ [var i]`. -/
noncomputable def coherentCanonicalVal (es : List EventForm) :
    MVTerm (Fin es.length) → freeQuotient es.length (eventsCoherentSetCube es) :=
  MVTerm.eval fun i ↦
    (MVAlgebra.FreeMVAlgebra.polyFilter (eventsCoherentSetCube es)).quotientMk
      (MVAlgebra.FreeMVAlgebra.var i)

/-- Action of `coherentCanonicalVal es` on variable `.var i`. -/
theorem coherentCanonicalVal_apply_var (es : List EventForm) (i : Fin es.length) :
    coherentCanonicalVal es (.var i) =
      (MVAlgebra.FreeMVAlgebra.polyFilter (eventsCoherentSetCube es)).quotientMk
        (MVAlgebra.FreeMVAlgebra.var i) := rfl

/-- Agreement of `coherentCanonicalVal es t` with the coherent-set quotient class of `mk t`. -/
theorem coherentCanonicalVal_eq_quotientMk (es : List EventForm) (t : MVTerm (Fin es.length)) :
    coherentCanonicalVal es t =
      (MVAlgebra.FreeMVAlgebra.polyFilter (eventsCoherentSetCube es)).quotientMk
        (MVAlgebra.FreeMVAlgebra.mk t) := by
  induction t with
  | var _ => rfl
  | zero => rfl
  | neg _ ih =>
    change MVTerm.eval _ (MVTerm.neg _) = _
    rw [MVTerm.eval_neg]
    change MVAlgebra.mvNeg (coherentCanonicalVal es _) = _
    rw [ih]
    exact (MVAlgebra.Filter.quotientMk_mvNeg _ _).symm
  | add _ _ ih1 ih2 =>
    change MVTerm.eval _ (MVTerm.add _ _) = _
    rw [MVTerm.eval_add]
    change MVAlgebra.mvAdd (coherentCanonicalVal es _) (coherentCanonicalVal es _) = _
    rw [ih1, ih2]
    exact (MVAlgebra.Filter.quotientMk_mvAdd _ _ _).symm

/-- A coherent valuation of `MVTerm (Fin es.length)` into `A` is a composition `f ∘ v_ℰ` for an
MV-isomorphism `f : Free(ℰ)/𝒞_ℰ ≃_MV A`. -/
def IsCoherentValuation (es : List EventForm) {A : Type u} [MVAlgebra A]
    (e : MVTerm (Fin es.length) → A) : Prop :=
  ∃ f : MVEquiv (freeQuotient es.length (eventsCoherentSetCube es)) A,
    ∀ t : MVTerm (Fin es.length), e t = f (coherentCanonicalVal es t)

/-- Semantic entailment `Φ ⊨_ℰ Ψ` in coherent MV-algebras over `es`. -/
def modelsCoMV (es : List EventForm) (Φ Ψ : ModalForm) : Prop :=
  ∀ (A : Type u) [MVAlgebra A], IsCoherentMV A →
    ∀ (e : MVTerm (Fin es.length) → A), IsCoherentValuation es e →
      ∀ (h : MVHom A unitInterval),
        h (e (translateBulletFin es Φ)) = MVAlgebra.mvOne →
          h (e (translateBulletFin es Ψ)) = MVAlgebra.mvOne

private lemma eval_translateBulletFin_hom (es : List EventForm)
    (h : MVHom (freeQuotient es.length (eventsCoherentSetCube es)) unitInterval)
    (Φ : ModalForm) (hΦ : ∀ φ ∈ modalEvents Φ, φ ∈ es) :
    h (coherentCanonicalVal es (translateBulletFin es Φ)) =
      bookEval es rfl (propoHomoCoheEvents es h).1 Φ := by
  rw [coherentCanonicalVal_eq_quotientMk]
  let β : Fin es.length → unitInterval := (propoHomoCoheEvents es h).1
  have hhom : h ((MVAlgebra.FreeMVAlgebra.polyFilter (eventsCoherentSetCube es)).quotientMk
      (MVAlgebra.FreeMVAlgebra.mk (translateBulletFin es Φ))) =
      (propoHomoCoheEvents es).symm (propoHomoCoheEvents es h)
        ((MVAlgebra.FreeMVAlgebra.polyFilter (eventsCoherentSetCube es)).quotientMk
          (MVAlgebra.FreeMVAlgebra.mk (translateBulletFin es Φ))) :=
    congrArg (fun φ : MVHom (freeQuotient es.length (eventsCoherentSetCube es))
      unitInterval ↦ φ _) ((propoHomoCoheEvents es).symm_apply_apply h).symm
  rw [hhom, propoHomoCoheEvents_symm_apply_quotientMk, MVAlgebra.FreeMVAlgebra.evalCube_mk]
  change (translateBulletFin es Φ).eval β = bookEval es rfl β Φ
  rw [eval_translateBulletFin es β Φ hΦ]; rfl

/-- Completeness of coherent MV-algebras for `FP(Ł, Ł)`: for modal formulas `Φ, Ψ` over atomic
events `es`, `FP.Derivable {Φ} Ψ` holds if and only if `modelsCoMV.{u} es Φ Ψ`. -/
theorem thmCoMVComp (Φ Ψ : ModalForm) {es : List EventForm}
    (hes : ∀ φ ∈ modalEvents Φ ∪ modalEvents Ψ, φ ∈ es) :
    FP.Derivable {Φ} Ψ ↔ modelsCoMV.{u} es Φ Ψ := by
  let vs := eventsVars es
  have hvs_all : ∀ x ∈ modalVars Φ ∪ modalVars Ψ, x ∈ vs := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxΦ | hxΨ
    · obtain ⟨φ, hφ, hkx⟩ := Finset.mem_biUnion.mp hxΦ
      exact mem_eventsVars.mpr ⟨φ, hes φ (Finset.mem_union_left _ hφ), hkx⟩
    · obtain ⟨φ, hφ, hkx⟩ := Finset.mem_biUnion.mp hxΨ
      exact mem_eventsVars.mpr ⟨φ, hes φ (Finset.mem_union_right _ hφ), hkx⟩
  have hes_Φ : ∀ φ ∈ modalEvents Φ, φ ∈ es := fun φ hφ ↦ hes φ (Finset.mem_union_left _ hφ)
  have hes_Ψ : ∀ φ ∈ modalEvents Ψ, φ ∈ es := fun φ hφ ↦ hes φ (Finset.mem_union_right _ hφ)
  have hcb := corComplCoherBooks Φ Ψ hvs_all hes
  dsimp only at hcb
  rw [hcb]
  change (∀ β ∈ eventsCoherentSetCube es, bookEval es rfl β Φ = MVAlgebra.mvOne →
      bookEval es rfl β Ψ = MVAlgebra.mvOne) ↔ modelsCoMV.{u} es Φ Ψ
  constructor
  · intro hbook A _ _ e ⟨f, hf⟩ h hΦ
    let h' : MVHom (freeQuotient es.length (eventsCoherentSetCube es)) unitInterval :=
      h.comp f.toMVHom
    have hΦ' : h' (coherentCanonicalVal es (translateBulletFin es Φ)) = MVAlgebra.mvOne := by
      simpa [h', hf] using hΦ
    rw [eval_translateBulletFin_hom es h' Φ hes_Φ] at hΦ'
    have hΨ' := hbook (propoHomoCoheEvents es h').1 (propoHomoCoheEvents es h').2 hΦ'
    rw [← eval_translateBulletFin_hom es h' Ψ hes_Ψ] at hΨ'
    simpa [h', hf] using hΨ'
  · intro hmod β hβ hΦ
    let Q := freeQuotient es.length (eventsCoherentSetCube es)
    let _ : MVAlgebra (ULift.{u} Q) :=
      { mvAdd := fun a b ↦ ULift.up (MVAlgebra.mvAdd a.down b.down)
        mvNeg := fun a ↦ ULift.up (MVAlgebra.mvNeg a.down)
        mvZero := ULift.up MVAlgebra.mvZero
        mvAdd_assoc := fun a b c ↦ congrArg ULift.up (MVAlgebra.mvAdd_assoc _ _ _)
        mvAdd_comm := fun a b ↦ congrArg ULift.up (MVAlgebra.mvAdd_comm _ _)
        mvAdd_zero := fun a ↦ congrArg ULift.up (MVAlgebra.mvAdd_zero _)
        mvNeg_neg := fun a ↦ congrArg ULift.up (MVAlgebra.mvNeg_neg _)
        mvAdd_neg_zero := fun a ↦ congrArg ULift.up (MVAlgebra.mvAdd_neg_zero _)
        lukasiewicz := fun a b ↦ congrArg ULift.up (MVAlgebra.lukasiewicz _ _) }
    let eLift : MVEquiv Q (ULift.{u} Q) :=
      { toEquiv := Equiv.ulift.symm, map_mvZero' := rfl, map_mvNeg' := fun _ ↦ rfl,
        map_mvAdd' := fun _ _ ↦ rfl }
    let downHom : MVHom (ULift.{u} Q) Q :=
      { toFun := ULift.down, map_mvZero' := rfl, map_mvNeg' := fun _ ↦ rfl,
        map_mvAdd' := fun _ _ ↦ rfl }
    have hcoh : IsCoherentMV (ULift.{u} Q) :=
      (isCoherentMV_congr eLift).mp (isCoherentMV_eventsQuotient es)
    let eVal : MVTerm (Fin es.length) → ULift.{u} Q := fun t ↦ eLift (coherentCanonicalVal es t)
    let hβHom : MVHom Q unitInterval := (propoHomoCoheEvents es).symm ⟨β, hβ⟩
    let hLift : MVHom (ULift.{u} Q) unitInterval := hβHom.comp downHom
    have heq : (propoHomoCoheEvents es hβHom).1 = β :=
      congrArg Subtype.val ((propoHomoCoheEvents es).apply_symm_apply ⟨β, hβ⟩)
    have hΦ' : hLift (eVal (translateBulletFin es Φ)) = MVAlgebra.mvOne := by
      change hβHom (coherentCanonicalVal es (translateBulletFin es Φ)) = MVAlgebra.mvOne
      rw [eval_translateBulletFin_hom es hβHom Φ hes_Φ, heq]; exact hΦ
    have hΨ' := hmod (ULift.{u} Q) hcoh eVal ⟨eLift, fun _ ↦ rfl⟩ hLift hΦ'
    change hβHom (coherentCanonicalVal es (translateBulletFin es Ψ)) = MVAlgebra.mvOne at hΨ'
    rwa [eval_translateBulletFin_hom es hβHom Ψ hes_Ψ, heq] at hΨ'

end AlgebraicSemanticsFPL

end Papers.arxiv_2303_06963
