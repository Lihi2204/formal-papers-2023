module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marzia Mazzotta, Vicent Pérez-Calabuig,
   Paola Stefanelli, "Set-theoretical solutions of the pentagon equation on Clifford
   semigroups", arXiv:2301.09944v1, https://arxiv.org/abs/2301.09944v1, DOI:
   https://doi.org/10.1007/s00233-024-10421-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09944.IdempotentInvariant

/-!
# Construction and Properties of Idempotent-Fixed Pentagon Solutions

This module formalizes Section 4 of `arXiv:2301.09944v1` (Mazzotta, Pérez-Calabuig, and
Stefanelli, *Set-theoretical solutions of the pentagon equation on Clifford semigroups*, lines
724–937):

1. **Idempotent-fixed solutions**: the predicate `IsIdempotentFixed`
   ($\theta_a(e) = e$ for all $a \in S$ and $e \in E(S)$), verification for the canonical solutions
   $\mathcal{I}$ (`PaperLib.PentagonEquation.idTheta`) and $\mathcal{F}$ (`cliffordIdemTheta`), and
   disjointness from idempotent-invariant solutions (`IsIdempotentInvariant`) whenever
   $|E(S)| > 1$.
2. **General and Clifford structural identities**: the composition law
   $\theta_e \circ \theta_{a e} = \theta_e$ and idempotence $\theta_e \circ \theta_e = \theta_e$
   (Proposition 18), together with the Clifford identities $b b^* \theta_a(b) = \theta_a(b)$,
   $(\theta_a(b))^* = \theta_{a b}(b^*)$, $\theta_a(b) (\theta_a(b))^* = b b^*$ (invariance of each
   maximal subgroup $G_e$ under $\theta_a$), and $\theta_a(b) = \theta_{a b b^*}(b)$ (hence
   $\theta_a(b) = \theta_{\varphi_{e, f}(a)}(b)$ for $f \le e$, $a \in G_e$, $b \in G_f$)
   (Proposition 19).
3. **Fiberwise extension construction**:
   `fixedExtensionTheta`, assembling group pentagon solutions $\theta^{[e]}$ on $G_e$ along
   transition maps $\epsilon_{e, f} : G_e \to G_f$ satisfying $\epsilon_{e, f} = \varphi_{e, f}$
   for $f \le e$ and conditions `(1)`–`(2)` into a global idempotent-fixed pentagon solution on
   `S` (Theorem 20), specialized to compatible families of idempotent group endomorphisms
   (Example 3).
4. **Epimorphic connecting-homomorphism construction**: the normal subgroup
   $N_e = \prod_{f \le e} \ker \varphi_{e, f}$ (`kernelProd`), canonical lift
   `epimorphicLift`, global idempotent-fixed pentagon solution `epimorphicExtensionTheta` when all
   connecting homomorphisms $\varphi_{e, f}$ ($f \le e$) are surjective (Corollary 21), and a
   concrete 6-element Clifford semigroup witness (`ZMod4Zmod2Clifford`,
   `zmod4Zmod2_epimorphic_witness`).
5. **Kernel decomposition and non-dichotomy witness**: characterization of
   `cliffordKernel` for idempotent-fixed solutions, decomposition $K = \bigcup_{e \in E(S)} K_e$
   for Theorem 20 extensions satisfying $\epsilon_{e, f}(e) = f$ for $e \le f$ (Proposition 22),
   and the 3-element Clifford monoid witness `threeElemOutTheta` that is neither
   idempotent-invariant nor idempotent-fixed (Example 4).

## Main declarations

- `IsIdempotentFixed`, `isIdempotentFixed_iff`, `isIdempotentFixed_idTheta`,
  `isIdempotentFixed_cliffordIdemTheta`,
  `IsIdempotentFixed.not_isIdempotentInvariant_of_nontrivial_idempotents`: Definition 17 and
  disjointness remark.
- `IsIdempotentFixed.theta_idempotent_comp_mul`, `IsIdempotentFixed.theta_idempotent_idem`:
  Proposition 18.
- `IsIdempotentFixed.theta_mul_star_mul`, `IsIdempotentFixed.mul_star_mul_theta`,
  `IsIdempotentFixed.isSemigroupInverse_theta`, `IsIdempotentFixed.star_theta_eq`,
  `IsIdempotentFixed.theta_mul_star_theta`, `IsIdempotentFixed.greenH_theta_self`,
  `IsIdempotentFixed.greenH_theta_of_greenH`, `IsIdempotentFixed.theta_mul_mul_star`,
  `IsIdempotentFixed.theta_coe_eq_connectingHom`, `IsIdempotentFixed.solu_fix_idemp`:
  Proposition 19 and fiber consequences.
- `fixedExtensionTheta`, `fixedExtensionTheta_mem_fiber`,
  `isSemigroupPentagon_fixedExtensionTheta`, `isIdempotentFixed_fixedExtensionTheta`: Theorem 20.
- `idempotentEndEpsilon`, `isSemigroupPentagon_fixedExtensionTheta_idempotentEnd`,
  `isIdempotentFixed_fixedExtensionTheta_idempotentEnd`,
  `fixedExtensionTheta_idempotentEnd_mem_fiber`: Example 3.
- `kernelProd`, `epimorphicLift`, `epimorphicExtensionTheta`,
  `epimorphicExtensionTheta_mem_fiber`, `isSemigroupPentagon_epimorphicExtensionTheta`,
  `isIdempotentFixed_epimorphicExtensionTheta`, `ZMod4Zmod2Clifford`,
  `zmod4Zmod2_epimorphic_witness`: Corollary 21 and concrete witness.
- `IsIdempotentFixed.mem_cliffordKernel_iff`, `IsIdempotentFixed.cliffordKernel_eq`,
  `cliffordKernel_fixedExtensionTheta`: Proposition 22.
- `threeElemOutTheta`, `isSemigroupPentagon_threeElemOutTheta`,
  `not_isIdempotentInvariant_threeElemOutTheta`, `not_isIdempotentFixed_threeElemOutTheta`:
  Example 4.

## Source correspondence

References `main.tex` (`arXiv:2301.09944v1`, Section 4):
- Definition 17 (lines 730–738): `IsIdempotentFixed`,
  `isIdempotentFixed_idTheta`, `isIdempotentFixed_cliffordIdemTheta`,
  `IsIdempotentFixed.not_isIdempotentInvariant_of_nontrivial_idempotents`.
- Proposition 18 (lines 742–747): `IsIdempotentFixed.theta_idempotent_comp_mul`,
  `IsIdempotentFixed.theta_idempotent_idem`.
- Proposition 19 (lines 750–801):
  `IsIdempotentFixed.mul_star_mul_theta`, `IsIdempotentFixed.star_theta_eq`,
  `IsIdempotentFixed.theta_mul_star_theta`, `IsIdempotentFixed.greenH_theta_self`,
  `IsIdempotentFixed.greenH_theta_of_greenH`, `IsIdempotentFixed.theta_mul_mul_star`,
  `IsIdempotentFixed.theta_coe_eq_connectingHom`, `IsIdempotentFixed.solu_fix_idemp`.
- Theorem 20 (lines 804–859):
  `fixedExtensionTheta`, `fixedExtensionTheta_mem_fiber`,
  `isSemigroupPentagon_fixedExtensionTheta`, `isIdempotentFixed_fixedExtensionTheta`.
- Example 3 (lines 863–870): `idempotentEndEpsilon`,
  `isSemigroupPentagon_fixedExtensionTheta_idempotentEnd`,
  `isIdempotentFixed_fixedExtensionTheta_idempotentEnd`,
  `fixedExtensionTheta_idempotentEnd_mem_fiber`.
- Corollary 21 (lines 875–890): `kernelProd`, `epimorphicLift`, `epimorphicExtensionTheta`,
  `epimorphicExtensionTheta_mem_fiber`, `isSemigroupPentagon_epimorphicExtensionTheta`,
  `isIdempotentFixed_epimorphicExtensionTheta`, `zmod4Zmod2_epimorphic_witness`.
- Proposition 22 (lines 897–913): `IsIdempotentFixed.mem_cliffordKernel_iff`,
  `IsIdempotentFixed.cliffordKernel_eq`, `cliffordKernel_fixedExtensionTheta`.
- Example 4 (lines 924–931): `threeElemOutTheta`,
  `isSemigroupPentagon_threeElemOutTheta`, `not_isIdempotentInvariant_threeElemOutTheta`,
  `not_isIdempotentFixed_threeElemOutTheta`.

## Formalization Notes

In `main.tex` (`arXiv:2301.09944v1`, Section 4, Corollary 21 proof,
lines 885–888), the proof defines $\epsilon_{e, f}(a) \in T_{e, f}$ via coset representatives of
$\ker \varphi_{f, e f}$ in $G_f$ satisfying $\varphi_{f, e f}(\epsilon_{e, f}(a)) =
\varphi_{e, e f}(a)$ and states that condition Eq. (10) of Theorem 20 holds for $\epsilon$. On
`ZMod4Zmod2Clifford` ($\mathbb{Z}/4\mathbb{Z} \sqcup \mathbb{Z}/2\mathbb{Z}$), all hypotheses of
Corollary 21 hold, yet no family $\epsilon_{e, f}$ satisfying
$\varphi_{f, e f}(\epsilon_{e, f}(a)) = \varphi_{e, e f}(a)$ satisfies condition Eq. (10) of
Theorem 20 (see `zmod4Zmod2_epimorphic_witness`). Corollary 21 itself (with $b'$ in
$\varphi_{f, e f}(b') = \varphi_{e, e f}(a)$ at line 882) holds unconditionally and is proved
directly in `isSemigroupPentagon_epimorphicExtensionTheta`.
-/

namespace Papers.arxiv_2301_09944

open YangBaxter PaperLib.PentagonEquation InverseSemigroup Semigroup

public section CoreIdempotentFixed

/-! ### 1. Idempotent-Fixed Solutions and General Identities -/

section DefinitionAndGeneralProperties

variable {S : Type*} [InverseSemigroup S]

/-- A map family $\theta : S \to S \to S$ on an inverse semigroup `S` is *idempotent-fixed*
($E(S)$-fixed) if $\theta_a(e) = e$ for all $a \in S$ and $e \in E(S)$. -/
@[nolint defsWithUnderscore]
def IsIdempotentFixed (θ : S → S → S) : Prop :=
  ∀ a : S, ∀ e ∈ idempotents S, θ a e = e

lemma isIdempotentFixed_def (θ : S → S → S) :
    IsIdempotentFixed θ = ∀ a : S, ∀ e ∈ idempotents S, θ a e = e := by rfl

@[grind =]
theorem isIdempotentFixed_iff {θ : S → S → S} :
    IsIdempotentFixed θ ↔ ∀ a : S, ∀ e ∈ idempotents S, θ a e = e := by exact Iff.rfl

/-- Evaluation of an idempotent-fixed map family $\theta$ at any idempotent $e \in E(S)$. -/
theorem IsIdempotentFixed.apply_idempotent {θ : S → S → S} (hfix : IsIdempotentFixed θ)
    (a : S) {e : S} (he : e ∈ idempotents S) : θ a e = e :=
  hfix a e he

/-- Transport of `IsIdempotentFixed` across a semigroup pentagon isomorphism. -/
theorem isIdempotentFixed_iff_of_isSemigroupPentagonIso {T : Type*} [InverseSemigroup T]
    {ψ : S ≃* T} {θ : S → S → S} {η : T → T → T} (hψ : IsPentagonThetaIso θ η ψ) :
    IsIdempotentFixed θ ↔ IsIdempotentFixed η := by
  constructor
  · intro hfix u f hf
    have hf' : ψ.symm f ∈ idempotents S := by
      rw [mem_idempotents_iff, ← map_mul, mem_idempotents_iff.mp hf]
    have h := hψ (ψ.symm u) (ψ.symm f)
    rw [hfix (ψ.symm u) (ψ.symm f) hf', ψ.apply_symm_apply, ψ.apply_symm_apply] at h
    exact h.symm
  · intro hfix a e he
    have he' : ψ e ∈ idempotents T := by
      rw [mem_idempotents_iff, ← map_mul, mem_idempotents_iff.mp he]
    exact ψ.injective ((hψ a e).trans (hfix (ψ a) (ψ e) he'))

variable (S) in
/-- The identity family $\mathcal{I}(a, b) = (a b, b)$ (`idTheta S`) is idempotent-fixed. -/
theorem isIdempotentFixed_idTheta : IsIdempotentFixed (idTheta S) :=
  fun a e _ ↦ idTheta_apply a e

variable (S) in
/-- The idempotent-projection family $\mathcal{F}(a, b) = (a b, b b^*)$ (`cliffordIdemTheta S`) is
idempotent-fixed on any inverse semigroup `S`. -/
theorem isIdempotentFixed_cliffordIdemTheta : IsIdempotentFixed (cliffordIdemTheta S) := by
  intro a e he
  rw [cliffordIdemTheta_apply, star_eq_self_of_mem_idempotents he, mem_idempotents_iff.mp he]

/-- On an inverse semigroup with more than one idempotent, no idempotent-fixed map family is also
idempotent-invariant (`IsIdempotentInvariant`). -/
theorem IsIdempotentFixed.not_isIdempotentInvariant_of_nontrivial_idempotents
    [Nontrivial (IdempotentPoset S)] {θ : S → S → S} (hfix : IsIdempotentFixed θ) :
    ¬ IsIdempotentInvariant θ := by
  intro hinv
  obtain ⟨e, f, hef⟩ := exists_pair_ne (IdempotentPoset S)
  have heq : e.val = f.val := by
    calc
      e.val = θ e.val e.val := (hfix e.val e.val e.isIdempotent).symm
      _ = θ e.val f.val := isIdempotentInvariant_iff.mp hinv e.val e.isIdempotent f.isIdempotent
      _ = f.val := hfix e.val f.val f.isIdempotent
  exact hef (IdempotentPoset.ext heq)

/-- For any idempotent-fixed semigroup pentagon family $\theta$, $\theta_e \circ \theta_{a e} =
\theta_e$ for all $a \in S$ and $e \in E(S)$. -/
theorem IsIdempotentFixed.theta_idempotent_comp_mul {θ : S → S → S}
    (hθ : IsPentagonTheta θ) (hfix : IsIdempotentFixed θ) (a : S) {e : S}
    (he : e ∈ idempotents S) : θ e ∘ θ (a * e) = θ e := by
  funext b
  have hp2 := hθ.theta_theta_eq a e b
  rwa [hfix a e he] at hp2

/-- Pointwise form of `IsIdempotentFixed.theta_idempotent_comp_mul`:
$\theta_e(\theta_{a e}(b)) = \theta_e(b)$ for all $a, b \in S$ and $e \in E(S)$. -/
theorem IsIdempotentFixed.theta_idempotent_theta_mul {θ : S → S → S}
    (hθ : IsPentagonTheta θ) (hfix : IsIdempotentFixed θ) (a : S) {e : S}
    (he : e ∈ idempotents S) (b : S) : θ e (θ (a * e) b) = θ e b :=
  congr_fun (hfix.theta_idempotent_comp_mul hθ a he) b

/-- For any idempotent-fixed semigroup pentagon family $\theta$ and $e \in E(S)$, the component map
$\theta_e : S \to S$ is idempotent ($\theta_e \circ \theta_e = \theta_e$). -/
theorem IsIdempotentFixed.theta_idempotent_idem {θ : S → S → S}
    (hθ : IsPentagonTheta θ) (hfix : IsIdempotentFixed θ) {e : S}
    (he : e ∈ idempotents S) : θ e ∘ θ e = θ e := by
  have h := hfix.theta_idempotent_comp_mul hθ e he
  rwa [mem_idempotents_iff.mp he] at h

/-- Pointwise idempotence $\theta_e(\theta_e(b)) = \theta_e(b)$ for $e \in E(S)$. -/
theorem IsIdempotentFixed.theta_idempotent_apply_idem {θ : S → S → S}
    (hθ : IsPentagonTheta θ) (hfix : IsIdempotentFixed θ) {e : S}
    (he : e ∈ idempotents S) (b : S) : θ e (θ e b) = θ e b :=
  congr_fun (hfix.theta_idempotent_idem hθ he) b

end DefinitionAndGeneralProperties

/-! ### 2. Structural Identities on Clifford Semigroups -/

section CliffordIdentities

variable {S : Type*} [InverseSemigroup S] {θ : S → S → S}

/-- Right absorption $\theta_a(b) (b b^*) = \theta_a(b)$ for any idempotent-fixed semigroup
pentagon family on a Clifford semigroup `S`. -/
theorem IsIdempotentFixed.theta_mul_star_mul (hC : IsCliffordSemigroup S)
    (hθ : IsPentagonTheta θ) (hfix : IsIdempotentFixed θ) (a b : S) :
    θ a b * (b * star b) = θ a b := by
  have hb_eq : b * (star b * b) = b := by rw [← mul_assoc, InverseSemigroup.mul_star_mul_self b]
  calc
    θ a b * (b * star b) = θ a b * (star b * b) := by rw [hC.mul_star_eq_star_mul b]
    _ = θ a b * θ (a * b) (star b * b) := by
          rw [hfix (a * b) (star b * b) (star_mul_self_mem_idempotents b)]
    _ = θ a (b * (star b * b)) := hθ.mul_theta_mul a b (star b * b)
    _ = θ a b := by rw [hb_eq]

/-- Left absorption $(b b^*) \theta_a(b) = \theta_a(b)$ for any idempotent-fixed semigroup pentagon
family on a Clifford semigroup `S`. -/
theorem IsIdempotentFixed.mul_star_mul_theta (hC : IsCliffordSemigroup S)
    (hθ : IsPentagonTheta θ) (hfix : IsIdempotentFixed θ) (a b : S) :
    (b * star b) * θ a b = θ a b :=
  (hC (b * star b) (mul_star_self_mem_idempotents b) (θ a b)).trans
    (hfix.theta_mul_star_mul hC hθ a b)

/-- For any idempotent-fixed semigroup pentagon family $\theta$ on a Clifford semigroup `S`,
$\theta_{a b}(b^*)$ is the semigroup inverse of $\theta_a(b)$ for all $a, b \in S$. -/
theorem IsIdempotentFixed.isSemigroupInverse_theta (hC : IsCliffordSemigroup S)
    (hθ : IsPentagonTheta θ) (hfix : IsIdempotentFixed θ) (a b : S) :
    IsSemigroupInverse (θ a b) (θ (a * b) (star b)) := by
  rw [isSemigroupInverse_iff]
  refine ⟨?_, ?_⟩
  · calc
      θ a b * θ (a * b) (star b) * θ a b
          = θ a (b * star b) * θ a b := by rw [hθ.mul_theta_mul a b (star b)]
      _ = (b * star b) * θ a b := by rw [hfix a (b * star b) (mul_star_self_mem_idempotents b)]
      _ = θ a b := hfix.mul_star_mul_theta hC hθ a b
  · calc
      θ (a * b) (star b) * θ a b * θ (a * b) (star b)
          = θ (a * b) (star b) * (θ a b * θ (a * b) (star b)) := mul_assoc _ _ _
      _ = θ (a * b) (star b) * θ a (b * star b) := by rw [hθ.mul_theta_mul a b (star b)]
      _ = θ (a * b) (star b) * (b * star b) := by
            rw [hfix a (b * star b) (mul_star_self_mem_idempotents b)]
      _ = θ (a * b) (star b) * (star b * star (star b)) := by
            rw [star_star, hC.mul_star_eq_star_mul b]
      _ = θ (a * b) (star b) := hfix.theta_mul_star_mul hC hθ (a * b) (star b)

/-- Involution formula $(\theta_a(b))^* = \theta_{a b}(b^*)$ for any idempotent-fixed semigroup
pentagon family on a Clifford semigroup `S`. -/
theorem IsIdempotentFixed.star_theta_eq (hC : IsCliffordSemigroup S)
    (hθ : IsPentagonTheta θ) (hfix : IsIdempotentFixed θ) (a b : S) :
    star (θ a b) = θ (a * b) (star b) :=
  ((isSemigroupInverse_iff_eq_star (θ a b) (θ (a * b) (star b))).mp
    (hfix.isSemigroupInverse_theta hC hθ a b)).symm

/-- Fiber-preservation identity $\theta_a(b) (\theta_a(b))^* = b b^*$ for any idempotent-fixed
semigroup pentagon family on a Clifford semigroup `S`. -/
theorem IsIdempotentFixed.theta_mul_star_theta (hC : IsCliffordSemigroup S)
    (hθ : IsPentagonTheta θ) (hfix : IsIdempotentFixed θ) (a b : S) :
    θ a b * star (θ a b) = b * star b := by
  rw [hfix.star_theta_eq hC hθ a b, hθ.mul_theta_mul a b (star b),
    hfix a (b * star b) (mul_star_self_mem_idempotents b)]

/-- For any idempotent-fixed semigroup pentagon family $\theta$ on a Clifford semigroup `S`,
$\theta_a(b)$ belongs to the maximal subgroup $G_{b b^*}$. -/
theorem IsIdempotentFixed.greenH_theta_self (hC : IsCliffordSemigroup S)
    (hθ : IsPentagonTheta θ) (hfix : IsIdempotentFixed θ) (a b : S) :
    GreenH (θ a b) (b * star b) :=
  (greenH_idempotent_iff hC ⟨b * star b, mul_star_self_mem_idempotents b⟩).mpr
    (hfix.theta_mul_star_theta hC hθ a b)

/-- Every maximal subgroup $G_e$ of a Clifford semigroup `S` is invariant under $\theta_a$ for any
idempotent-fixed semigroup pentagon family $\theta$. -/
theorem IsIdempotentFixed.greenH_theta_of_greenH (hC : IsCliffordSemigroup S)
    (hθ : IsPentagonTheta θ) (hfix : IsIdempotentFixed θ) (a : S)
    {e : IdempotentPoset S} {b : S} (hb : GreenH b e.val) :
    GreenH (θ a b) e.val := by
  have hbe : b * star b = e.val := (greenH_idempotent_iff hC e).mp hb
  exact hbe ▸ hfix.greenH_theta_self hC hθ a b

/-- First-argument idempotent restriction $\theta_a(b) = \theta_{a (b b^*)}(b)$ for any
idempotent-fixed semigroup pentagon family on a Clifford semigroup `S`. -/
theorem IsIdempotentFixed.theta_mul_mul_star (hC : IsCliffordSemigroup S)
    (hθ : IsPentagonTheta θ) (hfix : IsIdempotentFixed θ) (a b : S) :
    θ a b = θ (a * (b * star b)) b := by
  calc
    θ a b = θ a ((b * star b) * b) := by rw [InverseSemigroup.mul_star_mul_self b]
    _ = θ a (b * star b) * θ (a * (b * star b)) b := (hθ.mul_theta_mul a (b * star b) b).symm
    _ = (b * star b) * θ (a * (b * star b)) b := by
          rw [hfix a (b * star b) (mul_star_self_mem_idempotents b)]
    _ = θ (a * (b * star b)) b := hfix.mul_star_mul_theta hC hθ (a * (b * star b)) b

/-- Connecting-homomorphism invariance $\theta_a(b) = \theta_{\varphi_{e, f}(a)}(b)$ for $f \le e$,
$a \in G_e$, and $b \in G_f$ under an idempotent-fixed semigroup pentagon family on a Clifford
semigroup `S`. -/
theorem IsIdempotentFixed.theta_coe_eq_connectingHom (hC : IsCliffordSemigroup S)
    (hθ : IsPentagonTheta θ) (hfix : IsIdempotentFixed θ)
    {e f : IdempotentPoset S} (hfe : f ≤ e) (a : MaximalSubgroup e) (b : MaximalSubgroup f) :
    θ (a : S) (b : S) = θ ((connectingHom hC hfe a : MaximalSubgroup f) : S) (b : S) := by
  rw [hfix.theta_mul_mul_star hC hθ (a : S) (b : S), b.mul_star_coe,
    ← hC f.val f.isIdempotent (a : S), ← coe_connectingHom hC hfe a]

/-- Bundled three-part Clifford structural identity for an idempotent-fixed semigroup pentagon
family on a Clifford semigroup `S`. -/
theorem IsIdempotentFixed.solu_fix_idemp (hC : IsCliffordSemigroup S)
    (hθ : IsPentagonTheta θ) (hfix : IsIdempotentFixed θ) (a b : S) :
    θ a b = (b * star b) * θ a b ∧
      θ a b * star (θ a b) = b * star b ∧
      θ a b = θ (a * (b * star b)) b :=
  ⟨(hfix.mul_star_mul_theta hC hθ a b).symm,
    hfix.theta_mul_star_theta hC hθ a b,
    hfix.theta_mul_mul_star hC hθ a b⟩

end CliffordIdentities

/-! ### 3. Fiberwise Extension Construction and Endomorphism Family -/

section FiberwiseExtension

variable {S : Type*} [InverseSemigroup S]

/-- Assemble fiberwise maps $\theta^{[f]} : G_f \to G_f \to G_f$ and transition maps
$\epsilon_{e, f} : G_e \to G_f$ on a Clifford semigroup `S` into $\theta : S \to S \to S$ via
$\theta_a(b) = \theta^{[b b^*]}_{\epsilon_{a a^*, b b^*}(a)}(b)$. -/
@[nolint defsWithUnderscore]
def fixedExtensionTheta (hC : IsCliffordSemigroup S)
    (θG : ∀ e : IdempotentPoset S, MaximalSubgroup e → MaximalSubgroup e → MaximalSubgroup e)
    (ε : ∀ e f : IdempotentPoset S, MaximalSubgroup e → MaximalSubgroup f) (a b : S) : S :=
  (θG ⟨b * star b, mul_star_self_mem_idempotents b⟩
    (ε ⟨a * star a, mul_star_self_mem_idempotents a⟩
      ⟨b * star b, mul_star_self_mem_idempotents b⟩
      (toMaximalSubgroup hC a))
    (toMaximalSubgroup hC b) : S)

lemma fixedExtensionTheta_def (hC : IsCliffordSemigroup S)
    (θG : ∀ e : IdempotentPoset S, MaximalSubgroup e → MaximalSubgroup e → MaximalSubgroup e)
    (ε : ∀ e f : IdempotentPoset S, MaximalSubgroup e → MaximalSubgroup f) (a b : S) :
    fixedExtensionTheta hC θG ε a b =
      (θG ⟨b * star b, mul_star_self_mem_idempotents b⟩
        (ε ⟨a * star a, mul_star_self_mem_idempotents a⟩
          ⟨b * star b, mul_star_self_mem_idempotents b⟩
          (toMaximalSubgroup hC a))
        (toMaximalSubgroup hC b) : S) := by rfl

private lemma fixedExtensionTheta_congr
    (θG : ∀ e : IdempotentPoset S, MaximalSubgroup e → MaximalSubgroup e → MaximalSubgroup e)
    (ε : ∀ e f : IdempotentPoset S, MaximalSubgroup e → MaximalSubgroup f)
    {e₁ e₂ f₁ f₂ : IdempotentPoset S} (he : e₁ = e₂) (hf : f₁ = f₂)
    (a₁ : MaximalSubgroup e₁) (a₂ : MaximalSubgroup e₂) (ha : (a₁ : S) = (a₂ : S))
    (b₁ : MaximalSubgroup f₁) (b₂ : MaximalSubgroup f₂) (hb : (b₁ : S) = (b₂ : S)) :
    (θG f₁ (ε e₁ f₁ a₁) b₁ : S) = (θG f₂ (ε e₂ f₂ a₂) b₂ : S) := by
  cases he; cases hf
  obtain rfl := MaximalSubgroup.ext ha
  obtain rfl := MaximalSubgroup.ext hb
  rfl

/-- Evaluation of `fixedExtensionTheta` on elements $a \in G_e$ and $b \in G_f$:
$\theta_a(b) = \theta^{[f]}_{\epsilon_{e, f}(a)}(b)$. -/
@[simp, grind =]
theorem fixedExtensionTheta_mem_fiber (hC : IsCliffordSemigroup S)
    (θG : ∀ e : IdempotentPoset S, MaximalSubgroup e → MaximalSubgroup e → MaximalSubgroup e)
    (ε : ∀ e f : IdempotentPoset S, MaximalSubgroup e → MaximalSubgroup f)
    {e f : IdempotentPoset S} (a : MaximalSubgroup e) (b : MaximalSubgroup f) :
    fixedExtensionTheta hC θG ε (a : S) (b : S) = (θG f (ε e f a) b : S) :=
  fixedExtensionTheta_congr θG ε
    (IdempotentPoset.ext a.mul_star_coe) (IdempotentPoset.ext b.mul_star_coe)
    (toMaximalSubgroup hC (a : S)) a (coe_toMaximalSubgroup hC (a : S))
    (toMaximalSubgroup hC (b : S)) b (coe_toMaximalSubgroup hC (b : S))

private lemma isSemigroupPentagon_fixedExtensionTheta_aux (hC : IsCliffordSemigroup S)
    {θG : ∀ e : IdempotentPoset S, MaximalSubgroup e → MaximalSubgroup e → MaximalSubgroup e}
    (hθG : ∀ e : IdempotentPoset S, IsPentagonTheta (θG e))
    {ε : ∀ e f : IdempotentPoset S, MaximalSubgroup e → MaximalSubgroup f}
    (hε1_conn : ∀ (e f : IdempotentPoset S) {k : IdempotentPoset S} (hkf : k ≤ f)
      (a : MaximalSubgroup e) (b : MaximalSubgroup f) (c : MaximalSubgroup k),
      θG k (ε (e ⊓ f) k (connectingHom hC inf_le_left a * connectingHom hC inf_le_right b)) c =
        θG k (ε e k a * connectingHom hC hkf b) c)
    (hε1 : ∀ (e f h : IdempotentPoset S) (a : MaximalSubgroup e) (b : MaximalSubgroup f),
      θG h (ε (e ⊓ f) h (connectingHom hC inf_le_left a * connectingHom hC inf_le_right b)) =
        θG h (ε e h a * ε f h b))
    (hε2_le : ∀ (e f : IdempotentPoset S) {k : IdempotentPoset S} (hkf : k ≤ f)
      (a : MaximalSubgroup e) (b : MaximalSubgroup f),
      connectingHom hC hkf (θG f (ε e f a) b) = θG k (ε e k a) (connectingHom hC hkf b))
    (hε2_theta : ∀ (e f h : IdempotentPoset S) (a : MaximalSubgroup e) (b : MaximalSubgroup f),
      θG h (ε f h (θG f (ε e f a) b)) = θG h (θG h (ε e h a) (ε f h b))) :
    IsPentagonTheta (fixedExtensionTheta hC θG ε) := by
  suffices ∀ x y z : S,
      (fixedExtensionTheta hC θG ε x y * fixedExtensionTheta hC θG ε (x * y) z =
        fixedExtensionTheta hC θG ε x (y * z)) ∧
      (fixedExtensionTheta hC θG ε (fixedExtensionTheta hC θG ε x y)
        (fixedExtensionTheta hC θG ε (x * y) z) = fixedExtensionTheta hC θG ε y z) from
    ⟨fun x y z ↦ (this x y z).1, fun x y z ↦ (this x y z).2⟩
  intro x y z
  let e : IdempotentPoset S := ⟨x * star x, mul_star_self_mem_idempotents x⟩
  let f : IdempotentPoset S := ⟨y * star y, mul_star_self_mem_idempotents y⟩
  let h : IdempotentPoset S := ⟨z * star z, mul_star_self_mem_idempotents z⟩
  let a : MaximalSubgroup e := toMaximalSubgroup hC x
  let b : MaximalSubgroup f := toMaximalSubgroup hC y
  let c : MaximalSubgroup h := toMaximalSubgroup hC z
  have hxa : x = (a : S) := (coe_toMaximalSubgroup hC x).symm
  have hyb : y = (b : S) := (coe_toMaximalSubgroup hC y).symm
  have hzc : z = (c : S) := (coe_toMaximalSubgroup hC z).symm
  let ab : MaximalSubgroup (e ⊓ f) :=
    connectingHom hC inf_le_left a * connectingHom hC inf_le_right b
  let bc : MaximalSubgroup (f ⊓ h) :=
    connectingHom hC inf_le_left b * connectingHom hC inf_le_right c
  have hab : x * y = (ab : S) := by
    rw [hxa, hyb]; exact mul_eq_connectingHom_mul hC a b
  have hbc : y * z = (bc : S) := by
    rw [hyb, hzc]; exact mul_eq_connectingHom_mul hC b c
  refine ⟨?_, ?_⟩
  · rw [hab, hbc]
    conv_lhs => rw [hxa, hyb, hzc]
    conv_rhs => rw [hxa]
    rw [fixedExtensionTheta_mem_fiber, fixedExtensionTheta_mem_fiber,
      fixedExtensionTheta_mem_fiber, mul_eq_connectingHom_mul hC]
    apply congrArg Subtype.val
    rw [hε2_le e f inf_le_left a b, hε2_le (e ⊓ f) h inf_le_right ab c,
      hε1_conn e f inf_le_left a b (connectingHom hC inf_le_right c)]
    exact (hθG (f ⊓ h)).mul_theta_mul (ε e (f ⊓ h) a)
      (connectingHom hC inf_le_left b) (connectingHom hC inf_le_right c)
  · rw [hab]
    conv_lhs => rw [hxa, hyb, hzc]
    conv_rhs => rw [hyb, hzc]
    rw [fixedExtensionTheta_mem_fiber, fixedExtensionTheta_mem_fiber,
      fixedExtensionTheta_mem_fiber, fixedExtensionTheta_mem_fiber]
    apply congrArg Subtype.val
    rw [congr_fun (hε2_theta e f h a b) (θG h (ε (e ⊓ f) h ab) c),
      congr_fun (hε1 e f h a b) c]
    exact (hθG h).theta_theta_eq (ε e h a) (ε f h b) c

/-- Fiberwise construction of global pentagon solutions on a Clifford semigroup `S`: if each
$\theta^{[e]}$ is a semigroup pentagon family on $G_e$ and $\epsilon_{e, f} : G_e \to G_f$ extends
$\varphi_{e, f}$ ($f \le e$) while satisfying
$\theta^{[h]}_{\epsilon_{e \sqcap f, h}(a b)} =
\theta^{[h]}_{\epsilon_{e, h}(a) \epsilon_{f, h}(b)}$ and
$\epsilon_{f, h}(\theta^{[f]}_{\epsilon_{e, f}(a)}(b)) =
\theta^{[h]}_{\epsilon_{e, h}(a)}(\epsilon_{f, h}(b))$, then `fixedExtensionTheta hC θG ε`
satisfies `IsPentagonTheta`. -/
theorem isSemigroupPentagon_fixedExtensionTheta (hC : IsCliffordSemigroup S)
    {θG : ∀ e : IdempotentPoset S, MaximalSubgroup e → MaximalSubgroup e → MaximalSubgroup e}
    (hθG : ∀ e : IdempotentPoset S, IsPentagonTheta (θG e))
    {ε : ∀ e f : IdempotentPoset S, MaximalSubgroup e → MaximalSubgroup f}
    (hε_le : ∀ ⦃e f : IdempotentPoset S⦄ (hfe : f ≤ e), ε e f = connectingHom hC hfe)
    (hε1 : ∀ (e f h : IdempotentPoset S) (a : MaximalSubgroup e) (b : MaximalSubgroup f),
      θG h (ε (e ⊓ f) h (connectingHom hC inf_le_left a * connectingHom hC inf_le_right b)) =
        θG h (ε e h a * ε f h b))
    (hε2 : ∀ (e f h : IdempotentPoset S) (a : MaximalSubgroup e) (b : MaximalSubgroup f),
      ε f h (θG f (ε e f a) b) = θG h (ε e h a) (ε f h b)) :
    IsPentagonTheta (fixedExtensionTheta hC θG ε) :=
  isSemigroupPentagon_fixedExtensionTheta_aux hC hθG
    (fun e f {k} hkf a b c ↦ by rw [congr_fun (hε1 e f k a b) c, hε_le hkf])
    hε1
    (fun e f {k} hkf a b ↦ by
      have h := hε2 e f k a b
      rwa [hε_le hkf] at h)
    (fun e f h a b ↦ congrArg (θG h) (hε2 e f h a b))

/-- Whenever each fiber map $\theta^{[e]}$ is a semigroup pentagon family on $G_e$,
`fixedExtensionTheta hC θG ε` is idempotent-fixed on `S`. -/
theorem isIdempotentFixed_fixedExtensionTheta (hC : IsCliffordSemigroup S)
    {θG : ∀ e : IdempotentPoset S, MaximalSubgroup e → MaximalSubgroup e → MaximalSubgroup e}
    (hθG : ∀ e : IdempotentPoset S, IsPentagonTheta (θG e))
    (ε : ∀ e f : IdempotentPoset S, MaximalSubgroup e → MaximalSubgroup f) :
    IsIdempotentFixed (fixedExtensionTheta hC θG ε) := by
  intro x f₀ hf₀
  let e : IdempotentPoset S := ⟨x * star x, mul_star_self_mem_idempotents x⟩
  let f : IdempotentPoset S := ⟨f₀, hf₀⟩
  let a : MaximalSubgroup e := toMaximalSubgroup hC x
  have hx : x = (a : S) := (coe_toMaximalSubgroup hC x).symm
  have hf₀' : f₀ = ((1 : MaximalSubgroup f) : S) := rfl
  rw [hx, hf₀', fixedExtensionTheta_mem_fiber, (hθG f).apply_one]

/-- Transition family extending the connecting homomorphisms $\varphi_{e, f}$ ($f \le e$) by the
group identity $1 \in G_f$ when $f \not\le e$. -/
@[nolint defsWithUnderscore]
noncomputable def idempotentEndEpsilon (hC : IsCliffordSemigroup S)
    (e f : IdempotentPoset S) (x : MaximalSubgroup e) : MaximalSubgroup f :=
  let _ := Classical.propDecidable (f ≤ e)
  if hfe : f ≤ e then connectingHom hC hfe x else 1

lemma idempotentEndEpsilon_def (hC : IsCliffordSemigroup S)
    (e f : IdempotentPoset S) (x : MaximalSubgroup e) :
    idempotentEndEpsilon hC e f x =
      @dite _ (f ≤ e) (Classical.propDecidable (f ≤ e))
        (fun hfe ↦ connectingHom hC hfe x) (fun _ ↦ 1) := by rfl

@[simp, grind =]
theorem idempotentEndEpsilon_of_le (hC : IsCliffordSemigroup S)
    {e f : IdempotentPoset S} (hfe : f ≤ e) (x : MaximalSubgroup e) :
    idempotentEndEpsilon hC e f x = connectingHom hC hfe x := by
  rw [idempotentEndEpsilon_def]; simp only [hfe, ↓reduceDIte]

@[simp, grind =]
theorem idempotentEndEpsilon_of_not_le (hC : IsCliffordSemigroup S)
    {e f : IdempotentPoset S} (hfe : ¬ f ≤ e) (x : MaximalSubgroup e) :
    idempotentEndEpsilon hC e f x = 1 := by
  rw [idempotentEndEpsilon_def]; simp only [hfe, ↓reduceDIte]

/-- Any family of idempotent group endomorphisms $\gamma^{[e]} : G_e \to^* G_e$ commuting with
$\varphi_{e, f}$ ($f \le e$) defines a global pentagon solution on `S` via `fixedExtensionTheta`
and `idempotentEndEpsilon`. -/
theorem isSemigroupPentagon_fixedExtensionTheta_idempotentEnd (hC : IsCliffordSemigroup S)
    {γ : ∀ e : IdempotentPoset S, MaximalSubgroup e →* MaximalSubgroup e}
    (hγ_idem : ∀ (e : IdempotentPoset S) (b : MaximalSubgroup e), γ e (γ e b) = γ e b)
    (hγ_comm : ∀ ⦃e f : IdempotentPoset S⦄ (hfe : f ≤ e) (b : MaximalSubgroup e),
      connectingHom hC hfe (γ e b) = γ f (connectingHom hC hfe b)) :
    IsPentagonTheta
      (fixedExtensionTheta hC (fun e ↦ ofIdempotentEnd (γ e).toMulHom)
        (idempotentEndEpsilon hC)) := by
  refine isSemigroupPentagon_fixedExtensionTheta hC
    (fun e ↦ isPentagonTheta_ofIdempotentEnd (hγ_idem e))
    (fun e f hfe ↦ funext (idempotentEndEpsilon_of_le hC hfe))
    (fun _ _ _ _ _ ↦ funext fun _ ↦
      (ofIdempotentEnd_apply _ _ _).trans (ofIdempotentEnd_apply _ _ _).symm)
    (fun _ f h _ b ↦ ?_)
  rw [ofIdempotentEnd_apply, ofIdempotentEnd_apply]
  change idempotentEndEpsilon hC f h (γ f b) = γ h (idempotentEndEpsilon hC f h b)
  by_cases hhf : h ≤ f
  · rw [idempotentEndEpsilon_of_le hC hhf, idempotentEndEpsilon_of_le hC hhf, hγ_comm hhf b]
  · rw [idempotentEndEpsilon_of_not_le hC hhf, idempotentEndEpsilon_of_not_le hC hhf,
      map_one (γ h)]

/-- The global pentagon solution induced by compatible idempotent group endomorphisms
$\gamma^{[e]} : G_e \to^* G_e$ is idempotent-fixed. -/
theorem isIdempotentFixed_fixedExtensionTheta_idempotentEnd (hC : IsCliffordSemigroup S)
    {γ : ∀ e : IdempotentPoset S, MaximalSubgroup e →* MaximalSubgroup e}
    (hγ_idem : ∀ (e : IdempotentPoset S) (b : MaximalSubgroup e), γ e (γ e b) = γ e b) :
    IsIdempotentFixed
      (fixedExtensionTheta hC (fun e ↦ ofIdempotentEnd (γ e).toMulHom)
        (idempotentEndEpsilon hC)) :=
  isIdempotentFixed_fixedExtensionTheta hC
    (fun e ↦ isPentagonTheta_ofIdempotentEnd (hγ_idem e))
    (idempotentEndEpsilon hC)

/-- Fiberwise formula $\theta_a(b) = \gamma^{[f]}(b)$ for $a \in G_e$ and $b \in G_f$ in the
idempotent-endomorphism construction. -/
theorem fixedExtensionTheta_idempotentEnd_mem_fiber (hC : IsCliffordSemigroup S)
    (γ : ∀ e : IdempotentPoset S, MaximalSubgroup e →* MaximalSubgroup e)
    {e f : IdempotentPoset S} (a : MaximalSubgroup e) (b : MaximalSubgroup f) :
    fixedExtensionTheta hC (fun u ↦ ofIdempotentEnd (γ u).toMulHom)
        (idempotentEndEpsilon hC) (a : S) (b : S) = (γ f b : S) := by
  rw [fixedExtensionTheta_mem_fiber, ofIdempotentEnd_apply]
  rfl

end FiberwiseExtension

/-! ### 4. Epimorphic Connecting-Homomorphism Construction -/

section EpimorphicExtension

variable {S : Type*} [InverseSemigroup S]

/-- The normal subgroup $N_e = \prod_{f \le e} \ker \varphi_{e, f}$ of $G_e$ generated by the
kernels of all connecting homomorphisms out of $G_e$. -/
@[nolint defsWithUnderscore]
def kernelProd (hC : IsCliffordSemigroup S) (e : IdempotentPoset S) :
    Subgroup (MaximalSubgroup e) :=
  ⨆ (f : IdempotentPoset S) (hfe : f ≤ e), (connectingHom hC hfe).ker

lemma kernelProd_def (hC : IsCliffordSemigroup S) (e : IdempotentPoset S) :
    kernelProd hC e =
      ⨆ (f : IdempotentPoset S) (hfe : f ≤ e), (connectingHom hC hfe).ker := by rfl

/-- Every connecting-homomorphism kernel $\ker \varphi_{e, f}$ ($f \le e$) is contained in
`kernelProd hC e`. -/
theorem ker_connectingHom_le_kernelProd (hC : IsCliffordSemigroup S)
    {e f : IdempotentPoset S} (hfe : f ≤ e) :
    (connectingHom hC hfe).ker ≤ kernelProd hC e :=
  le_iSup₂_of_le f hfe le_rfl

/-- Canonical lift $\epsilon_{e, f}(a) \in G_f$ satisfying
$\varphi_{f, e \sqcap f}(\epsilon_{e, f}(a)) = \varphi_{e, e \sqcap f}(a)$ when all connecting
homomorphisms $\varphi_{u, v}$ ($v \le u$) are surjective. -/
@[nolint defsWithUnderscore]
noncomputable def epimorphicLift (hC : IsCliffordSemigroup S)
    (hsurj : ∀ ⦃e f : IdempotentPoset S⦄ (hfe : f ≤ e),
      Function.Surjective (connectingHom hC hfe))
    (e f : IdempotentPoset S) (a : MaximalSubgroup e) : MaximalSubgroup f :=
  (hsurj inf_le_right (connectingHom hC inf_le_left a)).choose

lemma epimorphicLift_def (hC : IsCliffordSemigroup S)
    (hsurj : ∀ ⦃e f : IdempotentPoset S⦄ (hfe : f ≤ e),
      Function.Surjective (connectingHom hC hfe))
    (e f : IdempotentPoset S) (a : MaximalSubgroup e) :
    epimorphicLift hC hsurj e f a =
      (hsurj inf_le_right (connectingHom hC inf_le_left a)).choose := by rfl

@[simp, grind =]
theorem connectingHom_epimorphicLift (hC : IsCliffordSemigroup S)
    (hsurj : ∀ ⦃e f : IdempotentPoset S⦄ (hfe : f ≤ e),
      Function.Surjective (connectingHom hC hfe))
    (e f : IdempotentPoset S) (a : MaximalSubgroup e) :
    connectingHom hC inf_le_right (epimorphicLift hC hsurj e f a) =
      connectingHom hC inf_le_left a :=
  (hsurj inf_le_right (connectingHom hC inf_le_left a)).choose_spec

/-- Global map family $\theta_a(b) = \theta^{[f]}_{b'}(b)$ ($\varphi_{f, e \sqcap f}(b') =
\varphi_{e, e \sqcap f}(a)$) on a Clifford semigroup `S` whose connecting homomorphisms are
surjective. -/
@[nolint defsWithUnderscore]
noncomputable def epimorphicExtensionTheta (hC : IsCliffordSemigroup S)
    (hsurj : ∀ ⦃e f : IdempotentPoset S⦄ (hfe : f ≤ e),
      Function.Surjective (connectingHom hC hfe))
    (θG : ∀ e : IdempotentPoset S, MaximalSubgroup e → MaximalSubgroup e → MaximalSubgroup e)
    (a b : S) : S :=
  fixedExtensionTheta hC θG (epimorphicLift hC hsurj) a b

lemma epimorphicExtensionTheta_def (hC : IsCliffordSemigroup S)
    (hsurj : ∀ ⦃e f : IdempotentPoset S⦄ (hfe : f ≤ e),
      Function.Surjective (connectingHom hC hfe))
    (θG : ∀ e : IdempotentPoset S, MaximalSubgroup e → MaximalSubgroup e → MaximalSubgroup e)
    (a b : S) :
    epimorphicExtensionTheta hC hsurj θG a b =
      fixedExtensionTheta hC θG (epimorphicLift hC hsurj) a b := by rfl

private lemma thetaG_eq_of_connectingHom_eq (hC : IsCliffordSemigroup S)
    {θG : ∀ e : IdempotentPoset S, MaximalSubgroup e → MaximalSubgroup e → MaximalSubgroup e}
    (h1 : ∀ (e : IdempotentPoset S) ⦃a b : MaximalSubgroup e⦄,
      a⁻¹ * b ∈ kernelProd hC e → θG e a = θG e b)
    {e f : IdempotentPoset S} (hfe : f ≤ e) {u v : MaximalSubgroup e}
    (huv : connectingHom hC hfe u = connectingHom hC hfe v) :
    θG e u = θG e v := by
  apply h1 e
  apply ker_connectingHom_le_kernelProd hC hfe
  rw [MonoidHom.mem_ker, map_mul, map_inv, huv, inv_mul_cancel]

private lemma connectingHom_apply_connectingHom (hC : IsCliffordSemigroup S)
    {e f g : IdempotentPoset S} (hef : e ≤ f) (hfg : f ≤ g) (x : MaximalSubgroup g) :
    connectingHom hC hef (connectingHom hC hfg x) = connectingHom hC (hef.trans hfg) x :=
  DFunLike.congr_fun (connectingHom_comp hC hef hfg) x

/-- Well-defined fiberwise evaluation of `epimorphicExtensionTheta`: for any $a \in G_e$,
$b \in G_f$, and any $b' \in G_f$ satisfying $\varphi_{f, e \sqcap f}(b') =
\varphi_{e, e \sqcap f}(a)$, `epimorphicExtensionTheta hC hsurj θG a b = θG f b' b`. -/
theorem epimorphicExtensionTheta_mem_fiber (hC : IsCliffordSemigroup S)
    (hsurj : ∀ ⦃e f : IdempotentPoset S⦄ (hfe : f ≤ e),
      Function.Surjective (connectingHom hC hfe))
    {θG : ∀ e : IdempotentPoset S, MaximalSubgroup e → MaximalSubgroup e → MaximalSubgroup e}
    (h1 : ∀ (e : IdempotentPoset S) ⦃a b : MaximalSubgroup e⦄,
      a⁻¹ * b ∈ kernelProd hC e → θG e a = θG e b)
    {e f : IdempotentPoset S} (a : MaximalSubgroup e) (b b' : MaximalSubgroup f)
    (hb' : connectingHom hC inf_le_right b' = connectingHom hC inf_le_left a) :
    epimorphicExtensionTheta hC hsurj θG (a : S) (b : S) = (θG f b' b : S) := by
  rw [epimorphicExtensionTheta_def, fixedExtensionTheta_mem_fiber]
  have hEq : θG f (epimorphicLift hC hsurj e f a) = θG f b' :=
    thetaG_eq_of_connectingHom_eq hC h1 (inf_le_right : e ⊓ f ≤ f)
      ((connectingHom_epimorphicLift hC hsurj e f a).trans hb'.symm)
  rw [hEq]

private lemma epimorphicLift_le_compat (hC : IsCliffordSemigroup S)
    (hsurj : ∀ ⦃e f : IdempotentPoset S⦄ (hfe : f ≤ e),
      Function.Surjective (connectingHom hC hfe))
    {θG : ∀ e : IdempotentPoset S, MaximalSubgroup e → MaximalSubgroup e → MaximalSubgroup e}
    (h1 : ∀ (e : IdempotentPoset S) ⦃a b : MaximalSubgroup e⦄,
      a⁻¹ * b ∈ kernelProd hC e → θG e a = θG e b)
    (h2 : ∀ ⦃e f : IdempotentPoset S⦄ (hfe : f ≤ e) (a b : MaximalSubgroup e),
      connectingHom hC hfe (θG e a b) =
        θG f (connectingHom hC hfe a) (connectingHom hC hfe b))
    (e f : IdempotentPoset S) {k : IdempotentPoset S} (hkf : k ≤ f)
    (a : MaximalSubgroup e) (b : MaximalSubgroup f) :
    connectingHom hC hkf (θG f (epimorphicLift hC hsurj e f a) b) =
      θG k (epimorphicLift hC hsurj e k a) (connectingHom hC hkf b) := by
  rw [h2 hkf]
  have hek_ef : e ⊓ k ≤ e ⊓ f := inf_le_inf_left e hkf
  have hproj :
      connectingHom hC (inf_le_right : e ⊓ k ≤ k)
          (connectingHom hC hkf (epimorphicLift hC hsurj e f a)) =
        connectingHom hC (inf_le_right : e ⊓ k ≤ k) (epimorphicLift hC hsurj e k a) := by
    calc
      connectingHom hC (inf_le_right : e ⊓ k ≤ k)
          (connectingHom hC hkf (epimorphicLift hC hsurj e f a))
          = connectingHom hC (inf_le_right.trans hkf : e ⊓ k ≤ f)
              (epimorphicLift hC hsurj e f a) :=
            connectingHom_apply_connectingHom hC inf_le_right hkf _
      _ = connectingHom hC (hek_ef.trans inf_le_right : e ⊓ k ≤ f)
            (epimorphicLift hC hsurj e f a) := rfl
      _ = connectingHom hC hek_ef
            (connectingHom hC inf_le_right (epimorphicLift hC hsurj e f a)) :=
            (connectingHom_apply_connectingHom hC hek_ef inf_le_right _).symm
      _ = connectingHom hC hek_ef (connectingHom hC inf_le_left a) := by
            rw [connectingHom_epimorphicLift]
      _ = connectingHom hC (inf_le_left : e ⊓ k ≤ e) a :=
            connectingHom_apply_connectingHom hC hek_ef inf_le_left a
      _ = connectingHom hC (inf_le_right : e ⊓ k ≤ k) (epimorphicLift hC hsurj e k a) :=
            (connectingHom_epimorphicLift hC hsurj e k a).symm
  rw [congr_fun (thetaG_eq_of_connectingHom_eq hC h1 (inf_le_right : e ⊓ k ≤ k) hproj)]

/-- When every connecting homomorphism $\varphi_{e, f}$ ($f \le e$) of a Clifford semigroup `S` is
surjective, `epimorphicExtensionTheta hC hsurj θG` satisfies `IsPentagonTheta` under left-coset
invariance along $N_e$ and $\varphi_{e, f}$-equivariance. -/
theorem isSemigroupPentagon_epimorphicExtensionTheta (hC : IsCliffordSemigroup S)
    (hsurj : ∀ ⦃e f : IdempotentPoset S⦄ (hfe : f ≤ e),
      Function.Surjective (connectingHom hC hfe))
    {θG : ∀ e : IdempotentPoset S, MaximalSubgroup e → MaximalSubgroup e → MaximalSubgroup e}
    (hθG : ∀ e : IdempotentPoset S, IsPentagonTheta (θG e))
    (h1 : ∀ (e : IdempotentPoset S) ⦃a b : MaximalSubgroup e⦄,
      a⁻¹ * b ∈ kernelProd hC e → θG e a = θG e b)
    (h2 : ∀ ⦃e f : IdempotentPoset S⦄ (hfe : f ≤ e) (a b : MaximalSubgroup e),
      connectingHom hC hfe (θG e a b) =
        θG f (connectingHom hC hfe a) (connectingHom hC hfe b)) :
    IsPentagonTheta (epimorphicExtensionTheta hC hsurj θG) := by
  have hmul : ∀ (e f h : IdempotentPoset S) (a : MaximalSubgroup e) (b : MaximalSubgroup f),
      θG h (epimorphicLift hC hsurj (e ⊓ f) h
          (connectingHom hC inf_le_left a * connectingHom hC inf_le_right b)) =
        θG h (epimorphicLift hC hsurj e h a * epimorphicLift hC hsurj f h b) := by
    intro e f h a b
    apply thetaG_eq_of_connectingHom_eq hC h1 (inf_le_right : (e ⊓ f) ⊓ h ≤ h)
    rw [connectingHom_epimorphicLift, map_mul, map_mul,
      connectingHom_apply_connectingHom hC inf_le_left inf_le_left a,
      connectingHom_apply_connectingHom hC inf_le_left inf_le_right b]
    have heh : (e ⊓ f) ⊓ h ≤ e ⊓ h := inf_le_inf_right h inf_le_left
    have hfh : (e ⊓ f) ⊓ h ≤ f ⊓ h := inf_le_inf_right h inf_le_right
    have ha_eq :
        connectingHom hC (inf_le_right : (e ⊓ f) ⊓ h ≤ h) (epimorphicLift hC hsurj e h a) =
          connectingHom hC ((inf_le_left : (e ⊓ f) ⊓ h ≤ e ⊓ f).trans inf_le_left) a := by
      calc
        connectingHom hC (inf_le_right : (e ⊓ f) ⊓ h ≤ h) (epimorphicLift hC hsurj e h a)
            = connectingHom hC (heh.trans inf_le_right) (epimorphicLift hC hsurj e h a) := rfl
        _ = connectingHom hC heh
              (connectingHom hC inf_le_right (epimorphicLift hC hsurj e h a)) :=
              (connectingHom_apply_connectingHom hC heh inf_le_right _).symm
        _ = connectingHom hC heh (connectingHom hC inf_le_left a) := by
              rw [connectingHom_epimorphicLift]
        _ = connectingHom hC (heh.trans inf_le_left) a :=
              connectingHom_apply_connectingHom hC heh inf_le_left a
    have hb_eq :
        connectingHom hC (inf_le_right : (e ⊓ f) ⊓ h ≤ h) (epimorphicLift hC hsurj f h b) =
          connectingHom hC ((inf_le_left : (e ⊓ f) ⊓ h ≤ e ⊓ f).trans inf_le_right) b := by
      calc
        connectingHom hC (inf_le_right : (e ⊓ f) ⊓ h ≤ h) (epimorphicLift hC hsurj f h b)
            = connectingHom hC (hfh.trans inf_le_right) (epimorphicLift hC hsurj f h b) := rfl
        _ = connectingHom hC hfh
              (connectingHom hC inf_le_right (epimorphicLift hC hsurj f h b)) :=
              (connectingHom_apply_connectingHom hC hfh inf_le_right _).symm
        _ = connectingHom hC hfh (connectingHom hC inf_le_left b) := by
              rw [connectingHom_epimorphicLift]
        _ = connectingHom hC (hfh.trans inf_le_left) b :=
              connectingHom_apply_connectingHom hC hfh inf_le_left b
    rw [ha_eq, hb_eq]
  refine isSemigroupPentagon_fixedExtensionTheta_aux hC hθG
    (fun e f k hkf a b c ↦ ?_) hmul
    (fun e f _ hkf a b ↦ epimorphicLift_le_compat hC hsurj h1 h2 e f hkf a b)
    (fun e f h a b ↦ ?_)
  · rw [congr_fun (hmul e f k a b) c]
    have hproj :
        connectingHom hC (inf_le_right : f ⊓ k ≤ k) (epimorphicLift hC hsurj f k b) =
          connectingHom hC (inf_le_right : f ⊓ k ≤ k) (connectingHom hC hkf b) := by
      rw [connectingHom_epimorphicLift, connectingHom_apply_connectingHom hC inf_le_right hkf b]
    have hbk : θG k (epimorphicLift hC hsurj e k a * epimorphicLift hC hsurj f k b) =
        θG k (epimorphicLift hC hsurj e k a * connectingHom hC hkf b) := by
      apply thetaG_eq_of_connectingHom_eq hC h1 (inf_le_right : f ⊓ k ≤ k)
      rw [map_mul, map_mul, hproj]
    exact congr_fun hbk c
  · apply thetaG_eq_of_connectingHom_eq hC h1 (inf_le_right : f ⊓ h ≤ h)
    rw [connectingHom_epimorphicLift, epimorphicLift_le_compat hC hsurj h1 h2 e f inf_le_left a b,
      epimorphicLift_le_compat hC hsurj h1 h2 e h inf_le_right a (epimorphicLift hC hsurj f h b),
      connectingHom_epimorphicLift]

/-- `epimorphicExtensionTheta hC hsurj θG` is idempotent-fixed whenever each $\theta^{[e]}$ is a
semigroup pentagon family on $G_e$. -/
theorem isIdempotentFixed_epimorphicExtensionTheta (hC : IsCliffordSemigroup S)
    (hsurj : ∀ ⦃e f : IdempotentPoset S⦄ (hfe : f ≤ e),
      Function.Surjective (connectingHom hC hfe))
    {θG : ∀ e : IdempotentPoset S, MaximalSubgroup e → MaximalSubgroup e → MaximalSubgroup e}
    (hθG : ∀ e : IdempotentPoset S, IsPentagonTheta (θG e)) :
    IsIdempotentFixed (epimorphicExtensionTheta hC hsurj θG) :=
  isIdempotentFixed_fixedExtensionTheta hC hθG (epimorphicLift hC hsurj)

end EpimorphicExtension

/-! ### 5. Kernel Characterization and Non-Dichotomy Witness -/

section KernelAndWitness

variable {S : Type*} [InverseSemigroup S]

/-- For any idempotent-fixed semigroup pentagon family $\theta$ on a Clifford semigroup `S`, an
element $a \in S$ belongs to `cliffordKernel θ` if and only if $\theta_e(a) = a a^*$ for every
$e \in E(S)$ with $e \le a$. -/
theorem IsIdempotentFixed.mem_cliffordKernel_iff {θ : S → S → S}
    (hC : IsCliffordSemigroup S) (hθ : IsPentagonTheta θ) (hfix : IsIdempotentFixed θ)
    {a : S} :
    a ∈ cliffordKernel θ ↔
      ∀ e ∈ idempotents S, cliffordLE e a → θ e a = a * star a := by
  rw [Papers.arxiv_2301_09944.mem_cliffordKernel_iff]
  refine forall₂_congr fun e _ ↦ imp_congr_right fun _ ↦ ⟨fun hidem ↦ ?_, fun hEq ↦ ?_⟩
  · have hms := hfix.theta_mul_star_theta hC hθ e a
    rwa [star_eq_self_of_mem_idempotents hidem, mem_idempotents_iff.mp hidem] at hms
  · rw [hEq]
    exact mul_star_self_mem_idempotents a

/-- Set-equality form of `IsIdempotentFixed.mem_cliffordKernel_iff`:
$K = \{a \in S \mid \forall e \in E(S),\; e \le a \implies \theta_e(a) = a a^*\}$. -/
theorem IsIdempotentFixed.cliffordKernel_eq {θ : S → S → S}
    (hC : IsCliffordSemigroup S) (hθ : IsPentagonTheta θ) (hfix : IsIdempotentFixed θ) :
    cliffordKernel θ =
      {a : S | ∀ e ∈ idempotents S, cliffordLE e a → θ e a = a * star a} :=
  Set.ext fun _ ↦ hfix.mem_cliffordKernel_iff hC hθ

/-- If $\epsilon_{e, f}(e) = f$ for all $e \le f$ in $E(S)$, then the kernel of
`fixedExtensionTheta hC θG ε` equals the union $\bigcup_{e \in E(S)} K_e$ of the fiberwise group
kernels $K_e = \{a \in G_e \mid \theta^{[e]}_e(a) = e\}$. -/
theorem cliffordKernel_fixedExtensionTheta (hC : IsCliffordSemigroup S)
    {θG : ∀ e : IdempotentPoset S, MaximalSubgroup e → MaximalSubgroup e → MaximalSubgroup e}
    (hθG : ∀ e : IdempotentPoset S, IsPentagonTheta (θG e))
    {ε : ∀ e f : IdempotentPoset S, MaximalSubgroup e → MaximalSubgroup f}
    (hε_one : ∀ ⦃e f : IdempotentPoset S⦄, e ≤ f → ε e f 1 = 1) :
    cliffordKernel (fixedExtensionTheta hC θG ε) =
      ⋃ e : IdempotentPoset S,
        (fun a : MaximalSubgroup e ↦ (a : S)) ''
          (thetaOneKer (hθG e) : Set (MaximalSubgroup e)) := by
  ext x
  rw [mem_cliffordKernel_iff, Set.mem_iUnion]
  constructor
  · intro hx
    let e : IdempotentPoset S := ⟨x * star x, mul_star_self_mem_idempotents x⟩
    let a : MaximalSubgroup e := toMaximalSubgroup hC x
    have hle : cliffordLE e.val x := by
      rw [cliffordLE_idempotent_left_iff e.isIdempotent]
      exact mem_idempotents_iff.mp e.isIdempotent
    have hidem : fixedExtensionTheta hC θG ε e.val x ∈ idempotents S :=
      hx e.val e.isIdempotent hle
    have hx_eq : x = (a : S) := (coe_toMaximalSubgroup hC x).symm
    have he_eq : e.val = ((1 : MaximalSubgroup e) : S) := rfl
    rw [he_eq, hx_eq, fixedExtensionTheta_mem_fiber, hε_one (le_refl e)] at hidem
    have hsq : θG e 1 a * θG e 1 a = θG e 1 a :=
      MaximalSubgroup.ext (mem_idempotents_iff.mp hidem)
    have hker : a ∈ thetaOneKer (hθG e) :=
      (mem_thetaOneKer_iff (hθG e) a).mpr (mul_left_cancel (hsq.trans (mul_one _).symm))
    exact ⟨e, a, hker, hx_eq.symm⟩
  · rintro ⟨e, a, ha, rfl⟩ f₀ hf₀ hle
    let f : IdempotentPoset S := ⟨f₀, hf₀⟩
    have hfe : f ≤ e := (cliffordLE_of_greenH hC (GreenH.refl f.val) a.2).mp hle
    change fixedExtensionTheta hC θG ε ((1 : MaximalSubgroup f) : S) (a : S) ∈ idempotents S
    rw [fixedExtensionTheta_mem_fiber, hε_one hfe, (mem_thetaOneKer_iff (hθG e) a).mp ha]
    exact e.isIdempotent

/-- The map family $\theta$ on `ThreeElemClifford` ($\{1, a, b\}$) sending
$\theta_1(x) = a$, $\theta_a(1) = \theta_b(1) = 1$, and
$\theta_a(a) = \theta_a(b) = \theta_b(a) = \theta_b(b) = a$. -/
@[nolint defsWithUnderscore]
def threeElemOutTheta (x y : ThreeElemClifford) : ThreeElemClifford :=
  match x.idx, y.idx with
  | true, _ => threeA
  | false, true => threeOne
  | false, false => threeA

lemma threeElemOutTheta_def (x y : ThreeElemClifford) :
    threeElemOutTheta x y =
      match x.idx, y.idx with
      | true, _ => threeA
      | false, true => threeOne
      | false, false => threeA := by rfl

@[simp, grind =] theorem threeElemOutTheta_threeOne (y : ThreeElemClifford) :
    threeElemOutTheta threeOne y = threeA := by rfl
@[simp, grind =] theorem threeElemOutTheta_threeA_threeOne :
    threeElemOutTheta threeA threeOne = threeOne := by rfl
@[simp, grind =] theorem threeElemOutTheta_threeA_threeA :
    threeElemOutTheta threeA threeA = threeA := by rfl
@[simp, grind =] theorem threeElemOutTheta_threeA_threeB :
    threeElemOutTheta threeA threeB = threeA := by rfl
@[simp, grind =] theorem threeElemOutTheta_threeB_threeOne :
    threeElemOutTheta threeB threeOne = threeOne := by rfl
@[simp, grind =] theorem threeElemOutTheta_threeB_threeA :
    threeElemOutTheta threeB threeA = threeA := by rfl
@[simp, grind =] theorem threeElemOutTheta_threeB_threeB :
    threeElemOutTheta threeB threeB = threeA := by rfl

/-- `threeElemOutTheta` satisfies `IsPentagonTheta` on `ThreeElemClifford`. -/
theorem isSemigroupPentagon_threeElemOutTheta : IsPentagonTheta threeElemOutTheta := by
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩ <;>
    rcases threeElemClifford_cases x with rfl | rfl | rfl <;>
    rcases threeElemClifford_cases y with rfl | rfl | rfl <;>
    rcases threeElemClifford_cases z with rfl | rfl | rfl <;>
    simp only [threeOne_mul, mul_threeOne, threeA_mul_threeA, threeA_mul_threeB, threeB_mul_threeA,
      threeB_mul_threeB, threeElemOutTheta_threeOne, threeElemOutTheta_threeA_threeOne,
      threeElemOutTheta_threeA_threeA, threeElemOutTheta_threeA_threeB,
      threeElemOutTheta_threeB_threeOne, threeElemOutTheta_threeB_threeA,
      threeElemOutTheta_threeB_threeB]

/-- `threeElemOutTheta` is not idempotent-invariant on `ThreeElemClifford`
($\theta_a(1) = 1 \ne a = \theta_a(a)$). -/
theorem not_isIdempotentInvariant_threeElemOutTheta :
    ¬ IsIdempotentInvariant threeElemOutTheta := by
  intro hinv
  have h1 : threeOne ∈ idempotents ThreeElemClifford := by
    rw [idempotents_threeElemClifford]; exact Set.mem_insert _ _
  have ha : threeA ∈ idempotents ThreeElemClifford := by
    rw [idempotents_threeElemClifford]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  exact threeOne_ne_threeA (isIdempotentInvariant_iff.mp hinv threeA h1 ha)

/-- `threeElemOutTheta` is not idempotent-fixed on `ThreeElemClifford`
($\theta_1(1) = a \ne 1$). -/
theorem not_isIdempotentFixed_threeElemOutTheta : ¬ IsIdempotentFixed threeElemOutTheta := by
  intro hfix
  have h1 : threeOne ∈ idempotents ThreeElemClifford := by
    rw [idempotents_threeElemClifford]; exact Set.mem_insert _ _
  exact threeOne_ne_threeA (hfix threeOne threeOne h1).symm

end KernelAndWitness

end CoreIdempotentFixed

/-! ### 6. Concrete Epimorphic Witness on $\mathbb{Z}/4\mathbb{Z} \sqcup \mathbb{Z}/2\mathbb{Z}$ -/

public section EpimorphicWitness

/-- Fiber group family over `Bool`: `Multiplicative (ZMod 2)` at `false` and
`Multiplicative (ZMod 4)` at `true`. -/
@[nolint defsWithUnderscore]
abbrev zmod4Zmod2Fiber : Bool → Type
  | false => Multiplicative (ZMod 2)
  | true => Multiplicative (ZMod 4)

/-- Canonical group structure on each fiber `zmod4Zmod2Fiber b`. -/
@[nolint defsWithUnderscore]
instance instGroupZmod4Zmod2Fiber (b : Bool) : Group (zmod4Zmod2Fiber b) :=
  match b with
  | false => inferInstanceAs (Group (Multiplicative (ZMod 2)))
  | true => inferInstanceAs (Group (Multiplicative (ZMod 4)))

/-- Reduction homomorphism $\mathbb{Z}/4\mathbb{Z} \to \mathbb{Z}/2\mathbb{Z}$ in multiplicative
form. -/
@[nolint defsWithUnderscore]
def zmod4ToZmod2 : Multiplicative (ZMod 4) →ₙ* Multiplicative (ZMod 2) where
  toFun x := Multiplicative.ofAdd (((Multiplicative.toAdd x).val : ℕ) : ZMod 2)
  map_mul' := by decide

lemma zmod4ToZmod2_def (x : Multiplicative (ZMod 4)) :
    zmod4ToZmod2 x = Multiplicative.ofAdd (((Multiplicative.toAdd x).val : ℕ) : ZMod 2) := by rfl

@[simp, grind =]
theorem zmod4ToZmod2_apply (x : Multiplicative (ZMod 4)) :
    zmod4ToZmod2 x = Multiplicative.ofAdd (((Multiplicative.toAdd x).val : ℕ) : ZMod 2) := by rfl

/-- Strong semilattice bundle over `Bool` projecting `Multiplicative (ZMod 4)` onto
`Multiplicative (ZMod 2)` modulo `2`. -/
@[expose, nolint defsWithUnderscore]
def zmod4Zmod2Bundle : StrongSemilatticeBundle Bool zmod4Zmod2Fiber where
  map
    | false, false, _ => MulHom.id (zmod4Zmod2Fiber false)
    | true, true, _ => MulHom.id (zmod4Zmod2Fiber true)
    | true, false, _ => zmod4ToZmod2
    | false, true, h => False.elim (Bool.false_ne_true (le_antisymm (Bool.false_le true) h))
  map_refl b _ := by cases b <;> rfl
  map_comp a b c h₁ h₂ _ := by
    cases a <;> cases b <;> cases c <;>
      first | rfl | exact False.elim (absurd h₁ (by decide)) |
        exact False.elim (absurd h₂ (by decide))

/-- Six-element Clifford semigroup `Multiplicative (ZMod 4) ⊔ Multiplicative (ZMod 2)`. -/
@[nolint defsWithUnderscore]
abbrev ZMod4Zmod2Clifford : Type := StrongSemilattice zmod4Zmod2Bundle.toGroupInverse

private abbrev z4z2Bot : IdempotentPoset ZMod4Zmod2Clifford :=
  ⟨⟨false, 1⟩, mem_idempotents_iff.mpr ((StrongSemilattice.mk_mul_mk
    (B := zmod4Zmod2Bundle.toGroupInverse) (α := false) 1 1).trans
    ((StrongSemilattice.mk_inj_iff (B := zmod4Zmod2Bundle.toGroupInverse)).mpr (mul_one _)))⟩

private abbrev z4z2Top : IdempotentPoset ZMod4Zmod2Clifford :=
  ⟨⟨true, 1⟩, mem_idempotents_iff.mpr ((StrongSemilattice.mk_mul_mk
    (B := zmod4Zmod2Bundle.toGroupInverse) (α := true) 1 1).trans
    ((StrongSemilattice.mk_inj_iff (B := zmod4Zmod2Bundle.toGroupInverse)).mpr (mul_one _)))⟩

private lemma z4z2_idem_cases (e : IdempotentPoset ZMod4Zmod2Clifford) :
    e = z4z2Bot ∨ e = z4z2Top := by
  rcases e with ⟨⟨b, g⟩, he⟩
  have hgg : (⟨b, g⟩ : ZMod4Zmod2Clifford) * ⟨b, g⟩ = ⟨b, g * g⟩ :=
    StrongSemilattice.mk_mul_mk (B := zmod4Zmod2Bundle.toGroupInverse) (α := b) g g
  have hg : g * g = g :=
    (StrongSemilattice.mk_inj_iff (B := zmod4Zmod2Bundle.toGroupInverse)).mp (hgg.symm.trans he)
  obtain rfl : g = 1 := mul_left_cancel (hg.trans (mul_one g).symm)
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma z4z2_idx_eq {e : IdempotentPoset ZMod4Zmod2Clifford}
    (x : MaximalSubgroup e) : (x : ZMod4Zmod2Clifford).idx = e.val.idx := by
  have hmul := x.mul_star_coe
  rcases x with ⟨⟨b, g⟩, _⟩
  change b = e.val.idx
  change (⟨b, g⟩ : ZMod4Zmod2Clifford) * ⟨b, g⁻¹⟩ = e.val at hmul
  rw [StrongSemilattice.mk_mul_mk] at hmul
  exact congrArg StrongSemilattice.idx hmul

private def zmod4Zmod2FromFiber (e : IdempotentPoset ZMod4Zmod2Clifford) :
    zmod4Zmod2Fiber e.val.idx ≃* MaximalSubgroup e where
  toFun g := ⟨⟨e.val.idx, ⟨g⟩⟩,
    (greenH_idempotent_iff (StrongSemilattice.isCliffordSemigroup_of_group zmod4Zmod2Bundle) e).mpr
      (by
        rcases z4z2_idem_cases e with rfl | rfl <;>
          exact (StrongSemilattice.mk_mul_mk (B := zmod4Zmod2Bundle.toGroupInverse)
            (α := _) ⟨g⟩ ⟨g⁻¹⟩).trans
            ((StrongSemilattice.mk_inj_iff (B := zmod4Zmod2Bundle.toGroupInverse)).mpr
              (GroupAsInverseSemigroup.ext (mul_inv_cancel g))))⟩
  invFun x := z4z2_idx_eq x ▸ (x : ZMod4Zmod2Clifford).val.val
  left_inv _ := rfl
  right_inv x := by
    have hb := z4z2_idx_eq x
    rcases x with ⟨⟨b, ⟨g⟩⟩, hx⟩
    change b = e.val.idx at hb
    cases hb; rfl
  map_mul' g₁ g₂ := MaximalSubgroup.ext
    (StrongSemilattice.mk_mul_mk (B := zmod4Zmod2Bundle.toGroupInverse)
      (α := e.val.idx) ⟨g₁⟩ ⟨g₂⟩).symm

private def zmod4Zmod2ThetaFiber :
    ∀ b : Bool, zmod4Zmod2Fiber b → zmod4Zmod2Fiber b → zmod4Zmod2Fiber b
  | false => idTheta (Multiplicative (ZMod 2))
  | true => groupTheta zmod4Transversal

private def zmod4Zmod2ThetaG (e : IdempotentPoset ZMod4Zmod2Clifford)
    (a b : MaximalSubgroup e) : MaximalSubgroup e :=
  zmod4Zmod2FromFiber e
    (zmod4Zmod2ThetaFiber e.val.idx
      ((zmod4Zmod2FromFiber e).symm a) ((zmod4Zmod2FromFiber e).symm b))

private lemma z4z2_connectingHom_bot_top (hfe : z4z2Bot ≤ z4z2Top)
    (x : MaximalSubgroup z4z2Top) :
    (zmod4Zmod2FromFiber z4z2Bot).symm
        (connectingHom (StrongSemilattice.isCliffordSemigroup_of_group zmod4Zmod2Bundle) hfe x) =
      zmod4ToZmod2 ((zmod4Zmod2FromFiber z4z2Top).symm x) := by
  apply (zmod4Zmod2FromFiber z4z2Bot).injective
  rw [MulEquiv.apply_symm_apply]
  apply MaximalSubgroup.ext
  obtain ⟨g, rfl⟩ := (zmod4Zmod2FromFiber z4z2Top).surjective x
  rw [MulEquiv.symm_apply_apply, coe_connectingHom]
  refine (StrongSemilattice.mul_of_ge (B := zmod4Zmod2Bundle.toGroupInverse)
    (show (false : Bool) ≤ true by decide) 1 ⟨g⟩).trans ?_
  exact (StrongSemilattice.mk_inj_iff (B := zmod4Zmod2Bundle.toGroupInverse)).mpr (one_mul _)

/-- On `ZMod4Zmod2Clifford`, every connecting homomorphism $\varphi_{e, f}$ ($f \le e$) is
surjective and there exists a fiberwise pentagon family $\theta^{[e]}$ satisfying every hypothesis
of the epimorphic extension construction, yet admitting no transition family $\epsilon_{e, f}$
satisfying $\varphi_{f, e \sqcap f}(\epsilon_{e, f}(a)) = \varphi_{e, e \sqcap f}(a)$ and
$\epsilon_{f, h}(\theta^{[f]}_{\epsilon_{e, f}(a)}(b)) =
\theta^{[h]}_{\epsilon_{e, h}(a)}(\epsilon_{f, h}(b))$. -/
theorem zmod4Zmod2_epimorphic_witness :
    let hC := StrongSemilattice.isCliffordSemigroup_of_group zmod4Zmod2Bundle
    (∀ ⦃e f : IdempotentPoset ZMod4Zmod2Clifford⦄ (hfe : f ≤ e),
      Function.Surjective (connectingHom hC hfe)) ∧
    ∃ θG : ∀ e : IdempotentPoset ZMod4Zmod2Clifford,
        MaximalSubgroup e → MaximalSubgroup e → MaximalSubgroup e,
      (∀ e : IdempotentPoset ZMod4Zmod2Clifford, IsPentagonTheta (θG e)) ∧
      (∀ (e : IdempotentPoset ZMod4Zmod2Clifford) ⦃a b : MaximalSubgroup e⦄,
        a⁻¹ * b ∈ kernelProd hC e → θG e a = θG e b) ∧
      (∀ ⦃e f : IdempotentPoset ZMod4Zmod2Clifford⦄ (hfe : f ≤ e) (a b : MaximalSubgroup e),
        connectingHom hC hfe (θG e a b) =
          θG f (connectingHom hC hfe a) (connectingHom hC hfe b)) ∧
      ¬ ∃ ε : ∀ e f : IdempotentPoset ZMod4Zmod2Clifford, MaximalSubgroup e → MaximalSubgroup f,
          (∀ ⦃e f : IdempotentPoset ZMod4Zmod2Clifford⦄ (hfe : f ≤ e),
            ε e f = connectingHom hC hfe) ∧
          (∀ (e f : IdempotentPoset ZMod4Zmod2Clifford) (a : MaximalSubgroup e),
            connectingHom hC inf_le_right (ε e f a) = connectingHom hC inf_le_left a) ∧
          (∀ (e f h : IdempotentPoset ZMod4Zmod2Clifford)
            (a : MaximalSubgroup e) (b : MaximalSubgroup f),
            ε f h (θG f (ε e f a) b) = θG h (ε e h a) (ε f h b)) := by
  let hC := StrongSemilattice.isCliffordSemigroup_of_group zmod4Zmod2Bundle
  have h01_mul : (⟨false, 1⟩ : ZMod4Zmod2Clifford) * ⟨true, 1⟩ = ⟨false, 1⟩ :=
    (StrongSemilattice.mul_of_ge (B := zmod4Zmod2Bundle.toGroupInverse)
      (show (false : Bool) ≤ true by decide) 1 1).trans
      ((StrongSemilattice.mk_inj_iff (B := zmod4Zmod2Bundle.toGroupInverse)).mpr rfl)
  have h10_mul : (⟨true, 1⟩ : ZMod4Zmod2Clifford) * ⟨false, 1⟩ = ⟨false, 1⟩ :=
    (StrongSemilattice.mul_of_le (B := zmod4Zmod2Bundle.toGroupInverse)
      (show (false : Bool) ≤ true by decide) 1 1).trans
      ((StrongSemilattice.mk_inj_iff (B := zmod4Zmod2Bundle.toGroupInverse)).mpr rfl)
  have h01 : z4z2Bot ≤ z4z2Top := IdempotentPoset.le_iff_mul_eq_left.mpr h01_mul
  have hnot_10 : ¬ z4z2Top ≤ z4z2Bot := fun hle ↦
    Bool.false_ne_true (congrArg StrongSemilattice.idx
      (h10_mul.symm.trans (IdempotentPoset.le_iff_mul_eq_left.mp hle)))
  have hconn_tf := z4z2_connectingHom_bot_top
  refine ⟨?_, zmod4Zmod2ThetaG, ?_, ?_, ?_, ?_⟩
  · intro e f hfe y
    rcases z4z2_idem_cases e with rfl | rfl <;> rcases z4z2_idem_cases f with rfl | rfl
    · exact ⟨y, by rw [connectingHom_refl hC]; rfl⟩
    · exact False.elim (hnot_10 hfe)
    · have hsurj_fn : Function.Surjective zmod4ToZmod2 := by intro z; revert z; decide
      obtain ⟨u, hu⟩ := hsurj_fn ((zmod4Zmod2FromFiber z4z2Bot).symm y)
      refine ⟨zmod4Zmod2FromFiber z4z2Top u, (zmod4Zmod2FromFiber z4z2Bot).symm.injective ?_⟩
      rw [hconn_tf hfe, MulEquiv.symm_apply_apply, hu]
    · exact ⟨y, by rw [connectingHom_refl hC]; rfl⟩
  · intro e
    have hiso : IsPentagonThetaIso (zmod4Zmod2ThetaFiber e.val.idx) (zmod4Zmod2ThetaG e)
        (zmod4Zmod2FromFiber e) := fun u v ↦ by
      change zmod4Zmod2FromFiber e _ = zmod4Zmod2FromFiber e _
      rw [MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
    rw [← hiso.isPentagonTheta_iff]
    rcases z4z2_idem_cases e with rfl | rfl
    · exact isPentagonTheta_idTheta
    · exact isPentagonTheta_zmod4
  · intro e a b hab
    rcases z4z2_idem_cases e with rfl | rfl
    · funext c
      exact congrArg (zmod4Zmod2FromFiber z4z2Bot)
        (by simp only [zmod4Zmod2ThetaFiber, idTheta_apply])
    · have hle_ker : kernelProd hC z4z2Top ≤
          zmod4EvenSubgroup.comap (zmod4Zmod2FromFiber z4z2Top).symm.toMonoidHom := by
        refine iSup₂_le fun f hfe x hx ↦ ?_
        rw [MonoidHom.mem_ker] at hx
        rcases z4z2_idem_cases f with rfl | rfl
        · have h0 := hconn_tf hfe x
          rw [hx, map_one] at h0
          have hm : (zmod4Zmod2FromFiber z4z2Top).symm x ∈ zmod4EvenSubgroup := by
            rw [mem_zmod4EvenSubgroup_iff]
            have hd : ∀ u : Multiplicative (ZMod 4), 1 = zmod4ToZmod2 u →
                Multiplicative.toAdd u = 0 ∨ Multiplicative.toAdd u = 2 := by decide
            exact hd ((zmod4Zmod2FromFiber z4z2Top).symm x) h0
          exact hm
        · rw [connectingHom_refl hC] at hx
          change x = 1 at hx; subst hx; exact Subgroup.one_mem _
      have hmem : ((zmod4Zmod2FromFiber z4z2Top).symm a)⁻¹ *
          (zmod4Zmod2FromFiber z4z2Top).symm b ∈ zmod4EvenSubgroup := by
        have hc : (zmod4Zmod2FromFiber z4z2Top).symm (a⁻¹ * b) ∈ zmod4EvenSubgroup := hle_ker hab
        rwa [map_mul, map_inv] at hc
      have hgk : ((zmod4Zmod2FromFiber z4z2Top).symm a)⁻¹ *
          (zmod4Zmod2FromFiber z4z2Top).symm b ∈ thetaOneKer isPentagonTheta_zmod4 :=
        thetaOneKer_zmod4.symm ▸ hmem
      have hth := theta_mul_mem_thetaOneKer isPentagonTheta_zmod4
        ((zmod4Zmod2FromFiber z4z2Top).symm a) hgk
      rw [mul_inv_cancel_left] at hth
      funext c
      exact congrArg (zmod4Zmod2FromFiber z4z2Top)
        (congr_fun hth ((zmod4Zmod2FromFiber z4z2Top).symm c)).symm
  · intro e f hfe a b
    rcases z4z2_idem_cases e with rfl | rfl <;> rcases z4z2_idem_cases f with rfl | rfl
    · rw [connectingHom_refl hC]; rfl
    · exact False.elim (hnot_10 hfe)
    · apply (zmod4Zmod2FromFiber z4z2Bot).symm.injective
      rw [hconn_tf hfe]
      change zmod4ToZmod2 ((zmod4Zmod2FromFiber z4z2Top).symm (zmod4Zmod2FromFiber z4z2Top _)) =
        (zmod4Zmod2FromFiber z4z2Bot).symm (zmod4Zmod2FromFiber z4z2Bot _)
      rw [MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply, hconn_tf hfe, hconn_tf hfe]
      change zmod4ToZmod2 (groupTheta zmod4Transversal _ _) =
        idTheta (Multiplicative (ZMod 2)) _ _
      rw [idTheta_apply]
      have hd : ∀ u v : Multiplicative (ZMod 4),
          zmod4ToZmod2 (groupTheta zmod4Transversal u v) =
            zmod4ToZmod2 v := by
        intro u v
        simp only [groupTheta_apply, zmod4Transversal_def]
        revert u v; decide
      exact hd ((zmod4Zmod2FromFiber z4z2Top).symm a) ((zmod4Zmod2FromFiber z4z2Top).symm b)
    · rw [connectingHom_refl hC]; rfl
  · rintro ⟨ε, -, hε_lift, hε2⟩
    have hinf : z4z2Bot ⊓ z4z2Top = z4z2Bot := inf_eq_left.mpr h01
    let s : Multiplicative (ZMod 2) → Multiplicative (ZMod 4) := fun x ↦
      (zmod4Zmod2FromFiber z4z2Top).symm (ε z4z2Bot z4z2Top (zmod4Zmod2FromFiber z4z2Bot x))
    have hs_proj : ∀ x : Multiplicative (ZMod 2), zmod4ToZmod2 (s x) = x := by
      intro x
      have hval : ((connectingHom hC (inf_le_right : z4z2Bot ⊓ z4z2Top ≤ z4z2Top)
          (ε z4z2Bot z4z2Top (zmod4Zmod2FromFiber z4z2Bot x)) :
            MaximalSubgroup (z4z2Bot ⊓ z4z2Top)) : ZMod4Zmod2Clifford) =
          ((connectingHom hC (inf_le_left : z4z2Bot ⊓ z4z2Top ≤ z4z2Bot)
            (zmod4Zmod2FromFiber z4z2Bot x) :
              MaximalSubgroup (z4z2Bot ⊓ z4z2Top)) : ZMod4Zmod2Clifford) :=
        congrArg Subtype.val (hε_lift z4z2Bot z4z2Top (zmod4Zmod2FromFiber z4z2Bot x))
      rw [coe_connectingHom hC, coe_connectingHom hC, hinf, ← coe_connectingHom hC h01,
        ← coe_connectingHom hC (le_refl z4z2Bot), connectingHom_refl hC] at hval
      have hsub :
          connectingHom hC h01 (ε z4z2Bot z4z2Top (zmod4Zmod2FromFiber z4z2Bot x)) =
          zmod4Zmod2FromFiber z4z2Bot x := MaximalSubgroup.ext hval
      have hsymm := congrArg (zmod4Zmod2FromFiber z4z2Bot).symm hsub
      rwa [hconn_tf h01, MulEquiv.symm_apply_apply] at hsymm
    have hs_eq : ∀ x y : Multiplicative (ZMod 2),
        s y = groupTheta zmod4Transversal (s x) (s y) := by
      intro x y
      have h := congrArg (zmod4Zmod2FromFiber z4z2Top).symm
        (hε2 z4z2Bot z4z2Bot z4z2Top (zmod4Zmod2FromFiber z4z2Bot x)
          (zmod4Zmod2FromFiber z4z2Bot y))
      have hbot : zmod4Zmod2ThetaG z4z2Bot
          (ε z4z2Bot z4z2Bot (zmod4Zmod2FromFiber z4z2Bot x))
          (zmod4Zmod2FromFiber z4z2Bot y) = zmod4Zmod2FromFiber z4z2Bot y := by
        change zmod4Zmod2FromFiber z4z2Bot (idTheta _ _ _) = _
        rw [idTheta_apply, MulEquiv.apply_symm_apply]
      have htop : (zmod4Zmod2FromFiber z4z2Top).symm
          (zmod4Zmod2ThetaG z4z2Top (ε z4z2Bot z4z2Top (zmod4Zmod2FromFiber z4z2Bot x))
            (ε z4z2Bot z4z2Top (zmod4Zmod2FromFiber z4z2Bot y))) =
          groupTheta zmod4Transversal (s x) (s y) :=
        (zmod4Zmod2FromFiber z4z2Top).symm_apply_apply _
      rwa [hbot, htop] at h
    let u₀ : Multiplicative (ZMod 4) := s (Multiplicative.ofAdd 0)
    let u₁ : Multiplicative (ZMod 4) := s (Multiplicative.ofAdd 1)
    have hp0 : zmod4ToZmod2 u₀ = Multiplicative.ofAdd 0 := hs_proj (Multiplicative.ofAdd 0)
    have hp1 : zmod4ToZmod2 u₁ = Multiplicative.ofAdd 1 := hs_proj (Multiplicative.ofAdd 1)
    have he01 : u₁ = groupTheta zmod4Transversal u₀ u₁ :=
      hs_eq (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 1)
    have he11 : u₁ = groupTheta zmod4Transversal u₁ u₁ :=
      hs_eq (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
    simp only [groupTheta_apply, zmod4Transversal_def] at he01 he11
    revert hp0 hp1 he01 he11
    generalize u₀ = v₀; generalize u₁ = v₁
    revert v₀ v₁; decide

end EpimorphicWitness

end Papers.arxiv_2301_09944
