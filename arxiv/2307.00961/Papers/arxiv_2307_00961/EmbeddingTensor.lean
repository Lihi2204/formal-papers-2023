module

public import Papers.arxiv_2307_00961.Defs

/-!
# Embedding Tensors on 3-Hom-Lie Algebras

Formalization of the main constructions, characterizations, functoriality, and examples of
embedding tensors on 3-Hom-Lie algebras from Section 2 of *Embedding tensors on 3-Hom-Lie algebras*
(`arXiv:2307.00961v1`).

## Main declarations

- `Papers.arxiv_2307_00961.ThreeHomLieAlgebra.hemisemidirectBracket`,
  `Papers.arxiv_2307_00961.ThreeHomLieAlgebra.hemisemidirectTwist`,
  `ThreeHomLieRep.hemisemidirect`: the hemisemidirect product 3-Hom-Leibniz algebra
  `L ⋉_ρ V` on `L × V` associated to a representation `(V; ρ, β)`.
- `Papers.arxiv_2307_00961.hemisemidirect_isThreeHomLeibniz_iff`: exact biconditional showing that
  `(L × V, [·, ·, ·]_ρ, α ⊕ β)` is a 3-Hom-Leibniz algebra if and only if `ρ` satisfies Eqs. (2.2)
  and (2.3).
- `not_converse_hemisemidirect_rep`: counterexample over any nontrivial commutative
  ring `K` showing that `(L × V, [·, ·, ·]_ρ, α ⊕ β)` being a 3-Hom-Leibniz algebra does not imply
  Eq. (2.4) of Definition 2.3.
- `EmbeddingTensor`, `IsEmbeddingTensor`: embedding tensors `T : V →ₗ[K] L`
  satisfying Eqs. (2.6)–(2.7).
- `graphSubmodule`, `isEmbeddingTensor_iff_graph_isSubalgebra`: Theorem 2.7
  characterizing embedding tensors via their graphs being 3-Hom-Leibniz subalgebras of `L ⋉_ρ V`.
- `Papers.arxiv_2307_00961.EmbeddingTensor.inducedThreeHomLeibniz`,
  `EmbeddingTensor.toThreeHomLeibnizHom`: Proposition 2.8 constructing the induced
  3-Hom-Leibniz algebra `(V, [·, ·, ·]_T, β)` and proving `T` is a 3-Hom-Leibniz homomorphism.
- `Papers.arxiv_2307_00961.EmbeddingTensorHom`, `Papers.arxiv_2307_00961.EmbeddingTensorEquiv`,
  `EmbeddingTensorHom.toThreeHomLeibnizHom`: Definition 2.9 and Proposition 2.10
  establishing functoriality of the induced 3-Hom-Leibniz algebra.
- `EmbeddingTensor.idAdjoint`, `ThreeHomLieAlgebra.IsDerivation`,
  `Papers.arxiv_2307_00961.EmbeddingTensor.ofSquareZeroDerivation`,
  `EmbeddingTensor.ofStrongCondition`, `ThreeHomLieAlgebra.piAdjointRep`,
  `EmbeddingTensor.sumPiAdjoint`, `EmbeddingTensor.projPiAdjoint`:
  Examples 2.11–2.15.

## Source correspondence

- `main.tex` (Section 2):
  - Proposition 2.5 (lines 197–225): `ThreeHomLieRep.hemisemidirect`,
    `hemisemidirect_isThreeHomLeibniz_iff`, `not_converse_hemisemidirect_rep`.
  - Definition 2.6 & Eqs. (2.6)–(2.7) (lines 228–236): `EmbeddingTensor`, `IsEmbeddingTensor`.
  - Theorem 2.7 (lines 240–254): `graphSubmodule`, `isEmbeddingTensor_iff_graph_isSubalgebra`.
  - Proposition 2.8 & Eq. (2.8) (lines 261–286): `EmbeddingTensor.inducedThreeHomLeibniz`,
    `EmbeddingTensor.toThreeHomLeibnizHom`.
  - Definition 2.9 & Eqs. (2.9)–(2.11) (lines 288–300): `EmbeddingTensorHom`,
    `EmbeddingTensorEquiv`.
  - Proposition 2.10 (lines 305–322): `EmbeddingTensorHom.toThreeHomLeibnizHom`.
  - Example 2.11 (lines 326–329): `EmbeddingTensor.idAdjoint`.
  - Example 2.12 (lines 331–334): `ThreeHomLieAlgebra.IsDerivation`,
    `EmbeddingTensor.ofSquareZeroDerivation`.
  - Example 2.13 (lines 336–345): `EmbeddingTensor.ofStrongCondition`.
  - Example 2.14 (lines 347–352): `ThreeHomLieAlgebra.piAdjointRep`,
    `EmbeddingTensor.sumPiAdjoint`.
  - Example 2.15 (lines 354–356): `EmbeddingTensor.projPiAdjoint`.
-/

public section

namespace Papers.arxiv_2307_00961

universe u v w

/-! ### Hemisemidirect product 3-Hom-Leibniz algebra -/

section Hemisemidirect

variable {K : Type u} {L : Type v} {V : Type w} [CommRing K]
  [AddCommGroup L] [Module K L] [AddCommGroup V] [Module K V]

/-- The hemisemidirect product twisting endomorphism `α ⊕ β : (L × V) →ₗ[K] (L × V)`. -/
def hemisemidirectTwist (α : L →ₗ[K] L) (β : V →ₗ[K] V) : (L × V) →ₗ[K] (L × V) :=
  LinearMap.prodMap α β

@[simp]
lemma hemisemidirectTwist_apply (α : L →ₗ[K] L) (β : V →ₗ[K] V) (p : L × V) :
    hemisemidirectTwist α β p = (α p.1, β p.2) := by rfl

/-- The hemisemidirect product trilinear bracket
`[(x, u), (y, v), (z, w)]_ρ = ([x, y, z], ρ(x, y)(w))` on `L × V`. -/
def hemisemidirectBracket (A : ThreeHomLieAlgebra K L)
    (ρ : L [⋀^Fin 2]→ₗ[K] (V →ₗ[K] V)) :
    (L × V) →ₗ[K] (L × V) →ₗ[K] (L × V) →ₗ[K] (L × V) where
  toFun p :=
    { toFun := fun q ↦
        { toFun := fun r ↦ (A.br p.1 q.1 r.1, alt2 ρ p.1 q.1 r.2)
          map_add' := fun r₁ r₂ ↦ Prod.ext (A.br_add_right p.1 q.1 r₁.1 r₂.1)
            (map_add (alt2 ρ p.1 q.1) r₁.2 r₂.2)
          map_smul' := fun c r ↦ Prod.ext (A.br_smul_right c p.1 q.1 r.1)
            (map_smul (alt2 ρ p.1 q.1) c r.2) }
      map_add' := fun q₁ q₂ ↦ by
        apply LinearMap.ext; intro r
        exact Prod.ext (A.br_add_mid p.1 q₁.1 q₂.1 r.1)
          (LinearMap.congr_fun (alt2_add_right ρ p.1 q₁.1 q₂.1) r.2)
      map_smul' := fun c q ↦ by
        apply LinearMap.ext; intro r
        exact Prod.ext (A.br_smul_mid c p.1 q.1 r.1)
          (LinearMap.congr_fun (alt2_smul_right ρ c p.1 q.1) r.2) }
  map_add' p₁ p₂ := by
    apply LinearMap.ext; intro q; apply LinearMap.ext; intro r
    exact Prod.ext (A.br_add_left p₁.1 p₂.1 q.1 r.1)
      (LinearMap.congr_fun (alt2_add_left ρ p₁.1 p₂.1 q.1) r.2)
  map_smul' c p := by
    apply LinearMap.ext; intro q; apply LinearMap.ext; intro r
    exact Prod.ext (A.br_smul_left c p.1 q.1 r.1)
      (LinearMap.congr_fun (alt2_smul_left ρ c p.1 q.1) r.2)

@[simp]
lemma hemisemidirectBracket_apply (A : ThreeHomLieAlgebra K L)
    (ρ : L [⋀^Fin 2]→ₗ[K] (V →ₗ[K] V)) (p q r : L × V) :
    hemisemidirectBracket A ρ p q r = (A.br p.1 q.1 r.1, alt2 ρ p.1 q.1 r.2) := by rfl

/-- Exact characterization of when the hemisemidirect product `(L × V, [·, ·, ·]_ρ, α ⊕ β)`
satisfies the 3-Hom-Leibniz algebra axioms: it holds if and only if `(ρ, β)` satisfies twist
equivariance and the commutator representation identity. -/
theorem hemisemidirect_isThreeHomLeibniz_iff (A : ThreeHomLieAlgebra K L)
    (ρ : L [⋀^Fin 2]→ₗ[K] (V →ₗ[K] V)) (β : V →ₗ[K] V) :
    ((∀ p q r : L × V,
        hemisemidirectTwist A.twist β (hemisemidirectBracket A ρ p q r) =
          hemisemidirectBracket A ρ (hemisemidirectTwist A.twist β p)
            (hemisemidirectTwist A.twist β q) (hemisemidirectTwist A.twist β r)) ∧
      (∀ p q r s t : L × V,
        hemisemidirectBracket A ρ (hemisemidirectTwist A.twist β p)
            (hemisemidirectTwist A.twist β q) (hemisemidirectBracket A ρ r s t) =
          hemisemidirectBracket A ρ (hemisemidirectBracket A ρ p q r)
            (hemisemidirectTwist A.twist β s) (hemisemidirectTwist A.twist β t) +
          hemisemidirectBracket A ρ (hemisemidirectTwist A.twist β r)
            (hemisemidirectBracket A ρ p q s) (hemisemidirectTwist A.twist β t) +
          hemisemidirectBracket A ρ (hemisemidirectTwist A.twist β r)
            (hemisemidirectTwist A.twist β s) (hemisemidirectBracket A ρ p q t))) ↔
    ((∀ x y : L, (alt2 ρ (A.twist x) (A.twist y)).comp β = β.comp (alt2 ρ x y)) ∧
      (∀ x y a b : L,
        (alt2 ρ (A.twist x) (A.twist y)).comp (alt2 ρ a b) -
          (alt2 ρ (A.twist a) (A.twist b)).comp (alt2 ρ x y) =
        (alt2 ρ (A.br x y a) (A.twist b) - alt2 ρ (A.br x y b) (A.twist a)).comp β)) := by
  constructor
  · rintro ⟨hmult, hjac⟩
    refine ⟨?_, ?_⟩
    · intro x y
      apply LinearMap.ext; intro w
      have h := congrArg Prod.snd (hmult (x, 0) (y, 0) (0, w))
      simpa using h.symm
    · intro x y a b
      apply LinearMap.ext; intro w
      have h := congrArg Prod.snd (hjac (x, 0) (y, 0) (a, 0) (b, 0) (0, w))
      simp only [hemisemidirectBracket_apply, hemisemidirectTwist_apply, Prod.snd_add] at h
      have hswap : alt2 ρ (A.twist a) (A.br x y b) (β w) =
          -alt2 ρ (A.br x y b) (A.twist a) (β w) := by
        rw [alt2_swap ρ (A.br x y b) (A.twist a)]
        rfl
      simp only [LinearMap.sub_apply, LinearMap.comp_apply]
      rw [h, hswap]
      abel
  · rintro ⟨h22, h23⟩
    refine ⟨?_, ?_⟩
    · intro p q r
      refine Prod.ext (A.twist_br p.1 q.1 r.1) ?_
      have h := LinearMap.congr_fun (h22 p.1 q.1) r.2
      exact h.symm
    · intro p q r s t
      refine Prod.ext (A.homFilippovJacobi_br p.1 q.1 r.1 s.1 t.1) ?_
      have h := LinearMap.congr_fun (h23 p.1 q.1 r.1 s.1) t.2
      simp only [LinearMap.sub_apply, LinearMap.comp_apply] at h
      have hswap : alt2 ρ (A.twist r.1) (A.br p.1 q.1 s.1) (β t.2) =
          -alt2 ρ (A.br p.1 q.1 s.1) (A.twist r.1) (β t.2) := by
        rw [alt2_swap ρ (A.br p.1 q.1 s.1) (A.twist r.1)]
        rfl
      simp only [hemisemidirectBracket_apply, hemisemidirectTwist_apply, Prod.snd_add]
      rw [hswap]
      have hsub := sub_eq_zero.mpr h
      have h0 :
          alt2 ρ (A.twist p.1) (A.twist q.1) (alt2 ρ r.1 s.1 t.2) -
            (alt2 ρ (A.br p.1 q.1 r.1) (A.twist s.1) (β t.2) +
              -alt2 ρ (A.br p.1 q.1 s.1) (A.twist r.1) (β t.2) +
              alt2 ρ (A.twist r.1) (A.twist s.1) (alt2 ρ p.1 q.1 t.2)) = 0 := by
        calc
          alt2 ρ (A.twist p.1) (A.twist q.1) (alt2 ρ r.1 s.1 t.2) -
              (alt2 ρ (A.br p.1 q.1 r.1) (A.twist s.1) (β t.2) +
                -alt2 ρ (A.br p.1 q.1 s.1) (A.twist r.1) (β t.2) +
                alt2 ρ (A.twist r.1) (A.twist s.1) (alt2 ρ p.1 q.1 t.2))
              = alt2 ρ (A.twist p.1) (A.twist q.1) (alt2 ρ r.1 s.1 t.2) -
                  alt2 ρ (A.twist r.1) (A.twist s.1) (alt2 ρ p.1 q.1 t.2) -
                (alt2 ρ (A.br p.1 q.1 r.1) (A.twist s.1) (β t.2) -
                  alt2 ρ (A.br p.1 q.1 s.1) (A.twist r.1) (β t.2)) := by abel
          _ = 0 := hsub
      exact sub_eq_zero.mp h0

/-- For any representation `(V; ρ, β)` of a 3-Hom-Lie algebra `(L, [·, ·, ·], α)`, the
hemisemidirect product `L ⋉_ρ V` on `L × V` is a 3-Hom-Leibniz algebra. -/
def ThreeHomLieRep.hemisemidirect {A : ThreeHomLieAlgebra K L}
    (R : ThreeHomLieRep A V) : ThreeHomLeibnizAlgebra K (L × V) where
  bracket := hemisemidirectBracket A R.rho
  twist := hemisemidirectTwist A.twist R.twist
  map_bracket :=
    ((hemisemidirect_isThreeHomLeibniz_iff A R.rho R.twist).mpr ⟨R.rho_twist, R.rho_comm⟩).1
  homLeibnizJacobi :=
    ((hemisemidirect_isThreeHomLeibniz_iff A R.rho R.twist).mpr ⟨R.rho_twist, R.rho_comm⟩).2

@[simp]
lemma ThreeHomLieRep.hemisemidirect_bracket {A : ThreeHomLieAlgebra K L}
    (R : ThreeHomLieRep A V) (p q r : L × V) :
    R.hemisemidirect.bracket p q r = (A.br p.1 q.1 r.1, R.act p.1 q.1 r.2) := by rfl

@[simp]
lemma ThreeHomLieRep.hemisemidirect_twist {A : ThreeHomLieAlgebra K L}
    (R : ThreeHomLieRep A V) (p : L × V) :
    R.hemisemidirect.twist p = (A.twist p.1, R.twist p.2) := by rfl

end Hemisemidirect

/-- Over any nontrivial commutative ring `K`, `L = Fin 4 → K` with the abelian 3-Hom-Lie structure
(`[·, ·, ·] = 0`, `α = id`), `V = K` with `β = id`, and the symplectic alternating action
`ρ(u, v) = (u₀ v₁ - u₁ v₀ + u₂ v₃ - u₃ v₂) • id_K` make `L × V` a genuine 3-Hom-Leibniz algebra
under `[·, ·, ·]_ρ` and `α ⊕ β` while the cyclic representation identity fails. -/
theorem not_converse_hemisemidirect_rep (K : Type u) [CommRing K] [Nontrivial K] :
    ∃ (A : ThreeHomLieAlgebra K (Fin 4 → K))
      (ρ : (Fin 4 → K) [⋀^Fin 2]→ₗ[K] (K →ₗ[K] K))
      (β : K →ₗ[K] K),
      (∃ _ : ThreeHomLeibnizAlgebra K ((Fin 4 → K) × K),
        (∀ p q r, hemisemidirectTwist A.twist β (hemisemidirectBracket A ρ p q r) =
          hemisemidirectBracket A ρ (hemisemidirectTwist A.twist β p)
            (hemisemidirectTwist A.twist β q) (hemisemidirectTwist A.twist β r)) ∧
        (∀ p q r s t, hemisemidirectBracket A ρ (hemisemidirectTwist A.twist β p)
            (hemisemidirectTwist A.twist β q) (hemisemidirectBracket A ρ r s t) =
          hemisemidirectBracket A ρ (hemisemidirectBracket A ρ p q r)
            (hemisemidirectTwist A.twist β s) (hemisemidirectTwist A.twist β t) +
          hemisemidirectBracket A ρ (hemisemidirectTwist A.twist β r)
            (hemisemidirectBracket A ρ p q s) (hemisemidirectTwist A.twist β t) +
          hemisemidirectBracket A ρ (hemisemidirectTwist A.twist β r)
            (hemisemidirectTwist A.twist β s) (hemisemidirectBracket A ρ p q t))) ∧
      ¬ (∀ x y a b : Fin 4 → K,
          (alt2 ρ (A.br x y a) (A.twist b)).comp β -
            (alt2 ρ (A.twist y) (A.twist a)).comp (alt2 ρ x b) =
          (alt2 ρ (A.twist a) (A.twist x)).comp (alt2 ρ y b) +
            (alt2 ρ (A.twist x) (A.twist y)).comp (alt2 ρ a b)) := by
  let A : ThreeHomLieAlgebra K (Fin 4 → K) :=
    { bracket := 0
      twist := LinearMap.id
      map_bracket := fun _ _ _ ↦ by simp only [alt3_zero, map_zero]
      homFilippovJacobi := fun _ _ _ _ _ ↦ by simp only [alt3_zero, add_zero] }
  have hAbr : ∀ x y z : Fin 4 → K, A.br x y z = 0 := fun _ _ _ ↦ rfl
  let ω : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (K →ₗ[K] K) :=
    { toFun := fun u ↦
        { toFun := fun v ↦ (u 0 * v 1 - u 1 * v 0 + u 2 * v 3 - u 3 * v 2) • LinearMap.id
          map_add' := fun v w ↦ by
            apply LinearMap.ext; intro c
            simp only [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.add_apply,
              Pi.add_apply, smul_eq_mul]; ring
          map_smul' := fun r v ↦ by
            apply LinearMap.ext; intro c
            simp only [LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply,
              RingHom.id_apply, smul_eq_mul]; ring }
      map_add' := fun u w ↦ by
        apply LinearMap.ext; intro v; apply LinearMap.ext; intro c
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          LinearMap.smul_apply, LinearMap.id_apply, Pi.add_apply, smul_eq_mul]; ring
      map_smul' := fun r u ↦ by
        apply LinearMap.ext; intro v; apply LinearMap.ext; intro c
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          LinearMap.id_apply, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring }
  let ρ : (Fin 4 → K) [⋀^Fin 2]→ₗ[K] (K →ₗ[K] K) :=
    mkAlt2 ω (fun u ↦ by
      apply LinearMap.ext; intro c
      simp only [ω, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, LinearMap.id_apply,
        LinearMap.zero_apply, smul_eq_mul]; ring)
  let β : K →ₗ[K] K := LinearMap.id
  have h22 : ∀ x y : Fin 4 → K, (alt2 ρ (A.twist x) (A.twist y)).comp β = β.comp (alt2 ρ x y) :=
    fun _ _ ↦ rfl
  have h23 : ∀ x y a b : Fin 4 → K,
      (alt2 ρ (A.twist x) (A.twist y)).comp (alt2 ρ a b) -
        (alt2 ρ (A.twist a) (A.twist b)).comp (alt2 ρ x y) =
      (alt2 ρ (A.br x y a) (A.twist b) - alt2 ρ (A.br x y b) (A.twist a)).comp β := by
    intro x y a b
    apply LinearMap.ext; intro c
    simp only [hAbr, alt2_zero_left, sub_self, LinearMap.zero_comp, LinearMap.zero_apply,
      LinearMap.sub_apply, LinearMap.comp_apply, A, LinearMap.id_apply, ρ, alt2_mkAlt2, ω,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hleib := (hemisemidirect_isThreeHomLeibniz_iff A ρ β).mpr ⟨h22, h23⟩
  let H : ThreeHomLeibnizAlgebra K ((Fin 4 → K) × K) :=
    { bracket := hemisemidirectBracket A ρ
      twist := hemisemidirectTwist A.twist β
      map_bracket := hleib.1
      homLeibnizJacobi := hleib.2 }
  refine ⟨A, ρ, β, ⟨H, hleib⟩, ?_⟩
  intro h24
  have hspec := LinearMap.congr_fun
    (h24 (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1) (Pi.single 3 1)) 1
  simp only [hAbr, alt2_zero_left, LinearMap.zero_comp, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.zero_apply, LinearMap.comp_apply, A, LinearMap.id_apply, ρ, alt2_mkAlt2, ω,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul, Pi.single_apply] at hspec
  norm_num at hspec

/-! ### Embedding tensors, graph characterization, and induced 3-Hom-Leibniz algebra -/

section EmbeddingTensorDefs

variable {K : Type u} {L : Type v} {V : Type w} [CommRing K]
  [AddCommGroup L] [Module K L] [AddCommGroup V] [Module K V]

/-- Predicate asserting that a `K`-linear map `T : V →ₗ[K] L` is an embedding tensor on a
3-Hom-Lie algebra `A` with respect to a representation `R`. -/
def IsEmbeddingTensor {A : ThreeHomLieAlgebra K L} (R : ThreeHomLieRep A V) (T : V →ₗ[K] L) :
    Prop :=
  (∀ u : V, T (R.twist u) = A.twist (T u)) ∧
  (∀ u v w : V, A.br (T u) (T v) (T w) = T (R.act (T u) (T v) w))

lemma isEmbeddingTensor_iff {A : ThreeHomLieAlgebra K L} (R : ThreeHomLieRep A V)
    (T : V →ₗ[K] L) :
    IsEmbeddingTensor R T ↔
      (∀ u : V, T (R.twist u) = A.twist (T u)) ∧
      (∀ u v w : V, A.br (T u) (T v) (T w) = T (R.act (T u) (T v) w)) := by rfl

/-- An embedding tensor on a 3-Hom-Lie algebra `(L, [·, ·, ·], α)` with respect to a representation
`(V; ρ, β)` is a `K`-linear map `T : V →ₗ[K] L` satisfying `T ∘ β = α ∘ T` and
`[Tu, Tv, Tw] = T(ρ(Tu, Tv)w)`. -/
@[ext]
structure EmbeddingTensor (A : ThreeHomLieAlgebra K L) (R : ThreeHomLieRep A V) where
  /-- The underlying `K`-linear map `T : V →ₗ[K] L`. -/
  toLinearMap : V →ₗ[K] L
  /-- Twist equivariance: `T(β(u)) = α(T(u))`. -/
  map_twist : ∀ u : V, toLinearMap (R.twist u) = A.twist (toLinearMap u)
  /-- Embedding tensor identity: `[Tu, Tv, Tw] = T(ρ(Tu, Tv)w)`. -/
  bracket_map : ∀ u v w : V,
    A.br (toLinearMap u) (toLinearMap v) (toLinearMap w) =
      toLinearMap (R.act (toLinearMap u) (toLinearMap v) w)

namespace EmbeddingTensor

variable {A : ThreeHomLieAlgebra K L} {R : ThreeHomLieRep A V}

instance : CoeFun (EmbeddingTensor A R) (fun _ ↦ V → L) where
  coe T := T.toLinearMap

lemma isEmbeddingTensor (T : EmbeddingTensor A R) : IsEmbeddingTensor R T.toLinearMap :=
  ⟨T.map_twist, T.bracket_map⟩

lemma twistEquiv_symm_map {T : EmbeddingTensor A R} (hA : A.IsRegular) (hR : R.IsRegular)
    (u : V) :
    T ((R.twistEquiv hR).symm u) = (A.twistEquiv hA).symm (T u) := by
  apply (A.twistEquiv hA).injective
  simp only [ThreeHomLieAlgebra.twistEquiv_apply, ThreeHomLieAlgebra.twist_twistEquiv_symm]
  rw [← T.map_twist, ThreeHomLieRep.twist_twistEquiv_symm]

end EmbeddingTensor

/-- The graph `Gr(T) = {(T u, u) | u ∈ V}` of a `K`-linear map `T : V →ₗ[K] L`, realized as a
`K`-submodule of `L × V`. -/
def graphSubmodule (T : V →ₗ[K] L) : Submodule K (L × V) :=
  Submodule.map (T.prod LinearMap.id) ⊤

lemma mem_graphSubmodule_iff (T : V →ₗ[K] L) (p : L × V) :
    p ∈ graphSubmodule T ↔ p.1 = T p.2 := by
  constructor
  · rintro ⟨u, _, rfl⟩
    rfl
  · intro hp
    refine ⟨p.2, Submodule.mem_top, ?_⟩
    exact Prod.ext hp.symm rfl

/-- A `K`-linear map `T : V →ₗ[K] L` is an embedding tensor on `A` with respect to `R` if and only
if its graph `Gr(T)` is a 3-Hom-Leibniz subalgebra of the hemisemidirect product `L ⋉_ρ V`. -/
theorem isEmbeddingTensor_iff_graph_isSubalgebra {A : ThreeHomLieAlgebra K L}
    (R : ThreeHomLieRep A V) (T : V →ₗ[K] L) :
    IsEmbeddingTensor R T ↔ R.hemisemidirect.IsSubalgebra (graphSubmodule T) := by
  constructor
  · rintro ⟨htw, hbr⟩
    refine ⟨?_, ?_⟩
    · intro p hp
      rw [mem_graphSubmodule_iff] at hp ⊢
      simp only [ThreeHomLieRep.hemisemidirect_twist, hp, htw]
    · intro p hp q hq r hr
      rw [mem_graphSubmodule_iff] at hp hq hr ⊢
      simp only [ThreeHomLieRep.hemisemidirect_bracket, hp, hq, hr, hbr]
  · rintro ⟨htw, hbr⟩
    refine ⟨?_, ?_⟩
    · intro u
      have hu : (T u, u) ∈ graphSubmodule T := (mem_graphSubmodule_iff T _).mpr rfl
      have h := htw (T u, u) hu
      rw [mem_graphSubmodule_iff] at h
      exact h.symm
    · intro u v w
      have hu : (T u, u) ∈ graphSubmodule T := (mem_graphSubmodule_iff T _).mpr rfl
      have hv : (T v, v) ∈ graphSubmodule T := (mem_graphSubmodule_iff T _).mpr rfl
      have hw : (T w, w) ∈ graphSubmodule T := (mem_graphSubmodule_iff T _).mpr rfl
      have h := hbr (T u, u) hu (T v, v) hv (T w, w) hw
      rw [mem_graphSubmodule_iff] at h
      exact h

/-- The induced trilinear bracket `[u, v, w]_T = ρ(Tu, Tv)w` on `V` associated to an embedding
tensor `T`. -/
@[expose] def EmbeddingTensor.inducedBracket {A : ThreeHomLieAlgebra K L} {R : ThreeHomLieRep A V}
    (T : EmbeddingTensor A R) : V →ₗ[K] V →ₗ[K] V →ₗ[K] V where
  toFun u :=
    { toFun := fun v ↦ R.act (T u) (T v)
      map_add' := fun v₁ v₂ ↦ by simp only [map_add, ThreeHomLieRep.act_add_right]
      map_smul' := fun c v ↦ by
        simp only [map_smul, ThreeHomLieRep.act_smul_right, RingHom.id_apply] }
  map_add' u₁ u₂ := by
    ext v w
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
      ThreeHomLieRep.act_add_left]
  map_smul' c u := by
    ext v w
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply, map_smul,
      ThreeHomLieRep.act_smul_left]

@[simp]
lemma EmbeddingTensor.inducedBracket_apply {A : ThreeHomLieAlgebra K L} {R : ThreeHomLieRep A V}
    (T : EmbeddingTensor A R) (u v w : V) :
    T.inducedBracket u v w = R.act (T u) (T v) w := by rfl

/-- An embedding tensor `T` induces a 3-Hom-Leibniz algebra structure `(V, [·, ·, ·]_T, β)` on `V`
with `[u, v, w]_T = ρ(Tu, Tv)w`. -/
@[expose] def EmbeddingTensor.inducedThreeHomLeibniz {A : ThreeHomLieAlgebra K L}
    {R : ThreeHomLieRep A V} (T : EmbeddingTensor A R) : ThreeHomLeibnizAlgebra K V where
  bracket := T.inducedBracket
  twist := R.twist
  map_bracket := fun u v w ↦ by
    simp only [EmbeddingTensor.inducedBracket_apply, T.map_twist]
    exact (R.act_twist_apply (T u) (T v) w).symm
  homLeibnizJacobi := fun s t u v w ↦ by
    simp only [EmbeddingTensor.inducedBracket_apply, ← T.bracket_map, T.map_twist]
    have h := R.act_comm_apply (T s) (T t) (T u) (T v) w
    have hswap : R.act (A.twist (T u)) (A.br (T s) (T t) (T v)) (R.twist w) =
        -R.act (A.br (T s) (T t) (T v)) (A.twist (T u)) (R.twist w) := by
      rw [R.act_swap (A.br (T s) (T t) (T v)) (A.twist (T u))]
      rfl
    rw [hswap]
    have hsub := sub_eq_zero.mpr h
    have h0 :
        R.act (A.twist (T s)) (A.twist (T t)) (R.act (T u) (T v) w) -
          (R.act (A.br (T s) (T t) (T u)) (A.twist (T v)) (R.twist w) +
            -R.act (A.br (T s) (T t) (T v)) (A.twist (T u)) (R.twist w) +
            R.act (A.twist (T u)) (A.twist (T v)) (R.act (T s) (T t) w)) = 0 := by
      calc
        R.act (A.twist (T s)) (A.twist (T t)) (R.act (T u) (T v) w) -
            (R.act (A.br (T s) (T t) (T u)) (A.twist (T v)) (R.twist w) +
              -R.act (A.br (T s) (T t) (T v)) (A.twist (T u)) (R.twist w) +
              R.act (A.twist (T u)) (A.twist (T v)) (R.act (T s) (T t) w))
            = R.act (A.twist (T s)) (A.twist (T t)) (R.act (T u) (T v) w) -
                R.act (A.twist (T u)) (A.twist (T v)) (R.act (T s) (T t) w) -
              (R.act (A.br (T s) (T t) (T u)) (A.twist (T v)) (R.twist w) -
                R.act (A.br (T s) (T t) (T v)) (A.twist (T u)) (R.twist w)) := by abel
        _ = 0 := hsub
    exact sub_eq_zero.mp h0

@[simp]
lemma EmbeddingTensor.inducedThreeHomLeibniz_bracket {A : ThreeHomLieAlgebra K L}
    {R : ThreeHomLieRep A V} (T : EmbeddingTensor A R) (u v w : V) :
    T.inducedThreeHomLeibniz.bracket u v w = R.act (T u) (T v) w := by rfl

@[simp]
lemma EmbeddingTensor.inducedThreeHomLeibniz_twist {A : ThreeHomLieAlgebra K L}
    {R : ThreeHomLieRep A V} (T : EmbeddingTensor A R) :
    T.inducedThreeHomLeibniz.twist = R.twist := by rfl

/-- Any embedding tensor `T` is a homomorphism of 3-Hom-Leibniz algebras from `(V, [·, ·, ·]_T, β)`
to `(L, [·, ·, ·], α)`. -/
def EmbeddingTensor.toThreeHomLeibnizHom {A : ThreeHomLieAlgebra K L} {R : ThreeHomLieRep A V}
    (T : EmbeddingTensor A R) :
    ThreeHomLeibnizHom T.inducedThreeHomLeibniz A.toThreeHomLeibnizAlgebra where
  toLinearMap := T.toLinearMap
  map_twist := T.map_twist
  map_bracket := fun u v w ↦ (T.bracket_map u v w).symm

/-! ### Homomorphisms of embedding tensors and functoriality -/

/-- A homomorphism from an embedding tensor `T'` to `T` consists of a 3-Hom-Lie endomorphism
`ψ_L : L → L` and a linear map `ψ_V : V → V` intertwining the twists, the embedding tensors, and
the representation action. -/
@[ext]
structure EmbeddingTensorHom {A : ThreeHomLieAlgebra K L} {R : ThreeHomLieRep A V}
    (T' T : EmbeddingTensor A R) where
  /-- The 3-Hom-Lie algebra endomorphism `ψ_L : L → L`. -/
  psiL : ThreeHomLieHom A A
  /-- The linear map `ψ_V : V → V`. -/
  psiV : V →ₗ[K] V
  /-- Twist commutation: `β ∘ ψ_V = ψ_V ∘ β`. -/
  comm_twist : ∀ u : V, R.twist (psiV u) = psiV (R.twist u)
  /-- Tensor intertwining: `T ∘ ψ_V = ψ_L ∘ T'`. -/
  comm_tensor : ∀ u : V, T (psiV u) = psiL (T' u)
  /-- Action equivariance: `ψ_V(ρ(x, y)u) = ρ(ψ_L(x), ψ_L(y))(ψ_V(u))`. -/
  comm_rho : ∀ x y : L, ∀ u : V, psiV (R.act x y u) = R.act (psiL x) (psiL y) (psiV u)

/-- An embedding tensor homomorphism `(ψ_L, ψ_V)` is an isomorphism if both `ψ_L` and `ψ_V` are
invertible (bijective). -/
def EmbeddingTensorHom.IsIso {A : ThreeHomLieAlgebra K L} {R : ThreeHomLieRep A V}
    {T' T : EmbeddingTensor A R} (φ : EmbeddingTensorHom T' T) : Prop :=
  φ.psiL.IsIso ∧ Function.Bijective φ.psiV

/-- An isomorphism between two embedding tensors `T'` and `T`. -/
@[ext]
structure EmbeddingTensorEquiv {A : ThreeHomLieAlgebra K L} {R : ThreeHomLieRep A V}
    (T' T : EmbeddingTensor A R) where
  /-- The 3-Hom-Lie algebra automorphism `ψ_L`. -/
  psiL : ThreeHomLieEquiv A A
  /-- The linear automorphism `ψ_V`. -/
  psiV : V ≃ₗ[K] V
  /-- Twist commutation: `β ∘ ψ_V = ψ_V ∘ β`. -/
  comm_twist : ∀ u : V, R.twist (psiV u) = psiV (R.twist u)
  /-- Tensor intertwining: `T ∘ ψ_V = ψ_L ∘ T'`. -/
  comm_tensor : ∀ u : V, T (psiV u) = psiL.toLinearEquiv (T' u)
  /-- Action equivariance: `ψ_V(ρ(x, y)u) = ρ(ψ_L(x), ψ_L(y))(ψ_V(u))`. -/
  comm_rho : ∀ x y : L, ∀ u : V,
    psiV (R.act x y u) = R.act (psiL.toLinearEquiv x) (psiL.toLinearEquiv y) (psiV u)

/-- If `(ψ_L, ψ_V)` is a homomorphism from `T'` to `T`, then `ψ_V` is a homomorphism of
3-Hom-Leibniz algebras from `(V, [·, ·, ·]_{T'}, β)` to `(V, [·, ·, ·]_T, β)`. -/
def EmbeddingTensorHom.toThreeHomLeibnizHom {A : ThreeHomLieAlgebra K L} {R : ThreeHomLieRep A V}
    {T' T : EmbeddingTensor A R} (φ : EmbeddingTensorHom T' T) :
    ThreeHomLeibnizHom T'.inducedThreeHomLeibniz T.inducedThreeHomLeibniz where
  toLinearMap := φ.psiV
  map_twist := fun u ↦ (φ.comm_twist u).symm
  map_bracket := fun u v w ↦ by
    simp only [EmbeddingTensor.inducedThreeHomLeibniz_bracket, φ.comm_rho, ← φ.comm_tensor]

end EmbeddingTensorDefs

/-! ### Examples of embedding tensors on 3-Hom-Lie algebras -/

section Examples

variable {K : Type u} {L : Type v} {V : Type w} [CommRing K]
  [AddCommGroup L] [Module K L] [AddCommGroup V] [Module K V]

/-- The identity map `Id : L → L` is an embedding tensor on `(L, [·, ·, ·], α)` with respect to
the adjoint representation. -/
def EmbeddingTensor.idAdjoint (A : ThreeHomLieAlgebra K L) :
    EmbeddingTensor A A.adjointRep where
  toLinearMap := LinearMap.id
  map_twist _ := rfl
  bracket_map _ _ _ := rfl

@[simp]
lemma EmbeddingTensor.idAdjoint_apply (A : ThreeHomLieAlgebra K L) (x : L) :
    EmbeddingTensor.idAdjoint A x = x := by rfl

/-- A derivation of a 3-Hom-Lie algebra `(L, [·, ·, ·], α)` is a linear map `D : L →ₗ[K] L`
commuting with `α` and satisfying `D([x, y, z]) = [Dx, y, z] + [x, Dy, z] + [x, y, Dz]`. -/
def ThreeHomLieAlgebra.IsDerivation (A : ThreeHomLieAlgebra K L) (D : L →ₗ[K] L) : Prop :=
  (∀ x : L, A.twist (D x) = D (A.twist x)) ∧
  (∀ x y z : L, D (A.br x y z) = A.br (D x) y z + A.br x (D y) z + A.br x y (D z))

/-- Any derivation `D` of a 3-Hom-Lie algebra `A` satisfying `D² = 0` is an embedding tensor on
`A` with respect to the adjoint representation. -/
def EmbeddingTensor.ofSquareZeroDerivation (A : ThreeHomLieAlgebra K L) (D : L →ₗ[K] L)
    (hD : A.IsDerivation D) (hsq : D.comp D = 0) :
    EmbeddingTensor A A.adjointRep where
  toLinearMap := D
  map_twist := fun u ↦ (hD.1 u).symm
  bracket_map := fun u v w ↦ by
    have hsq_apply : ∀ x, D (D x) = 0 := fun x ↦ LinearMap.congr_fun hsq x
    have hd := hD.2 (D u) (D v) w
    rw [hsq_apply u, hsq_apply v, A.br_zero_left, A.br_zero_mid, zero_add, zero_add] at hd
    exact hd.symm

@[simp]
lemma EmbeddingTensor.ofSquareZeroDerivation_apply (A : ThreeHomLieAlgebra K L) (D : L →ₗ[K] L)
    (hD : A.IsDerivation D) (hsq : D.comp D = 0) (u : L) :
    EmbeddingTensor.ofSquareZeroDerivation A D hD hsq u = D u := by rfl

/-- If `f : V →ₗ[K] L` satisfies `α(f(u)) = f(β(u))` and `f(ρ(x, f(u))v) = [x, f(u), f(v)]` for
all `x ∈ L` and `u, v ∈ V`, then `f` is an embedding tensor on `A` with respect to `(V; ρ, β)`. -/
def EmbeddingTensor.ofStrongCondition {A : ThreeHomLieAlgebra K L} (R : ThreeHomLieRep A V)
    (f : V →ₗ[K] L)
    (htw : ∀ u : V, A.twist (f u) = f (R.twist u))
    (hstr : ∀ (x : L) (u v : V), f (R.act x (f u) v) = A.br x (f u) (f v)) :
    EmbeddingTensor A R where
  toLinearMap := f
  map_twist := fun u ↦ (htw u).symm
  bracket_map := fun u v w ↦ (hstr (f u) v w).symm

/-- The diagonal adjoint action of a 3-Hom-Lie algebra `A` on `Fin n → L` (i.e. `⊕ⁿ L`). -/
def ThreeHomLieAlgebra.piAdjointRho (A : ThreeHomLieAlgebra K L) (n : ℕ) :
    L [⋀^Fin 2]→ₗ[K] ((Fin n → L) →ₗ[K] (Fin n → L)) :=
  mkAlt2
    ({ toFun := fun x ↦
        { toFun := fun y ↦
            { toFun := fun v i ↦ A.br x y (v i)
              map_add' := fun v w ↦ by ext i; exact A.br_add_right x y (v i) (w i)
              map_smul' := fun c v ↦ by ext i; exact A.br_smul_right c x y (v i) }
          map_add' := fun y₁ y₂ ↦ by
            apply LinearMap.ext; intro v; ext i; exact A.br_add_mid x y₁ y₂ (v i)
          map_smul' := fun c y ↦ by
            apply LinearMap.ext; intro v; ext i; exact A.br_smul_mid c x y (v i) }
       map_add' := fun x₁ x₂ ↦ by
        apply LinearMap.ext; intro y; apply LinearMap.ext; intro v; ext i
        exact A.br_add_left x₁ x₂ y (v i)
       map_smul' := fun c x ↦ by
        apply LinearMap.ext; intro y; apply LinearMap.ext; intro v; ext i
        exact A.br_smul_left c x y (v i) } : L →ₗ[K] L →ₗ[K] ((Fin n → L) →ₗ[K] (Fin n → L)))
    (fun x ↦ by
      apply LinearMap.ext; intro v; ext i
      exact A.br_self_12 x (v i))

/-- The diagonal twist `⊕ⁿ α` on `Fin n → L`. -/
def ThreeHomLieAlgebra.piTwist (A : ThreeHomLieAlgebra K L) (n : ℕ) :
    (Fin n → L) →ₗ[K] (Fin n → L) where
  toFun v i := A.twist (v i)
  map_add' v w := by ext i; exact map_add A.twist (v i) (w i)
  map_smul' c v := by ext i; exact map_smul A.twist c (v i)

/-- The `n`-fold direct sum `(Fin n → L; ρ, ⊕ⁿ α)` is a representation of the 3-Hom-Lie algebra
`A`. -/
def ThreeHomLieAlgebra.piAdjointRep (A : ThreeHomLieAlgebra K L) (n : ℕ) :
    ThreeHomLieRep A (Fin n → L) where
  rho := A.piAdjointRho n
  twist := A.piTwist n
  rho_twist := fun x y ↦ by
    apply LinearMap.ext; intro v; ext i
    exact A.adjointRep.act_twist_apply x y (v i)
  rho_comm := fun x y a b ↦ by
    apply LinearMap.ext; intro v; ext i
    exact A.adjointRep.act_comm_apply x y a b (v i)
  rho_jacobi := fun x y a b ↦ by
    apply LinearMap.ext; intro v; ext i
    exact A.adjointRep.act_jacobi_apply x y a b (v i)

@[simp]
lemma ThreeHomLieAlgebra.piAdjointRep_act (A : ThreeHomLieAlgebra K L) (n : ℕ)
    (x y : L) (v : Fin n → L) (i : Fin n) :
    (A.piAdjointRep n).act x y v i = A.br x y (v i) := by rfl

@[simp]
lemma ThreeHomLieAlgebra.piAdjointRep_twist (A : ThreeHomLieAlgebra K L) (n : ℕ)
    (v : Fin n → L) (i : Fin n) :
    (A.piAdjointRep n).twist v i = A.twist (v i) := by rfl

/-- The summation map `T(x₁, ..., xₙ) = ∑ i, xᵢ` is an embedding tensor on `A` with respect to
`(⊕ⁿ L; ρ, ⊕ⁿ α)`. -/
def EmbeddingTensor.sumPiAdjoint (A : ThreeHomLieAlgebra K L) (n : ℕ) :
    EmbeddingTensor A (A.piAdjointRep n) where
  toLinearMap :=
    { toFun := fun v ↦ ∑ i : Fin n, v i
      map_add' := fun v w ↦ Finset.sum_add_distrib
      map_smul' := fun c v ↦ by simp [Finset.smul_sum] }
  map_twist := fun v ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, ThreeHomLieAlgebra.piAdjointRep_twist, map_sum]
  bracket_map := fun u v w ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, ThreeHomLieAlgebra.piAdjointRep_act]
    change A.br (∑ i, u i) (∑ i, v i) (∑ i, w i) = ∑ i, A.br (∑ j, u j) (∑ j, v j) (w i)
    exact map_sum (A.adMap ![∑ i, u i, ∑ i, v i]) w Finset.univ

@[simp]
lemma EmbeddingTensor.sumPiAdjoint_apply (A : ThreeHomLieAlgebra K L) (n : ℕ) (v : Fin n → L) :
    EmbeddingTensor.sumPiAdjoint A n v = ∑ i : Fin n, v i := by rfl

/-- The `i`-th coordinate projection `Tᵢ(x₁, ..., xₙ) = xᵢ` is an embedding tensor on `A` with
respect to `(⊕ⁿ L; ρ, ⊕ⁿ α)`. -/
def EmbeddingTensor.projPiAdjoint (A : ThreeHomLieAlgebra K L) (n : ℕ) (i : Fin n) :
    EmbeddingTensor A (A.piAdjointRep n) where
  toLinearMap := LinearMap.proj i
  map_twist _ := rfl
  bracket_map _ _ _ := rfl

@[simp]
lemma EmbeddingTensor.projPiAdjoint_apply (A : ThreeHomLieAlgebra K L) (n : ℕ) (i : Fin n)
    (v : Fin n → L) :
    EmbeddingTensor.projPiAdjoint A n i v = v i := by rfl

end Examples

end Papers.arxiv_2307_00961
