module

public import PaperLib.RingTheory.Derivation.Polynomial
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Derivation.Lie

/-!
# Deformation Algorithm for Multidimensional Integrable PDEs

This module formalizes the algebraic deformation algorithm for lifting `(1+1)`-dimensional
evolutionary partial differential equations with order-zero conserved densities to
`(D+1)`-dimensional evolutionary systems, following Sections 1 and 2 of Matteo Casati and
Danda Zhang, *"Multidimensional Integrable Deformations of Integrable PDEs"*
(`arXiv:2305.08449v1`).

Given a `(1+1)`-dimensional multi-component evolutionary system
$$u^i_t = F^i(u, u_x, \dots, u_{xn}), \qquad i \in \kappa,$$
modeled on the differential polynomial ring `MvPolynomial (κ × ℕ) R` in the jet variables
`u^i_{xp} = \partial_x^p u^i` (represented by `MvPolynomial.X (i, p)`), we define:
* the order-zero embedding `embedOrderZero` sending functions of `u^i` alone into
  the full jet polynomial ring at jet order `0`;
* the formal total spatial derivative `jetTotalDerivX` ($\partial_x$, defined via canonical
  `MvPolynomial.differentialDeriv`) and total evolutionary time derivative `jetTotalDerivT`
  ($\partial_t$);
* the conservation law predicate `IsJetConservationLaw` ($\partial_t \rho_\alpha =
  \partial_x J_\alpha$);
* the deformed differential polynomial evaluation `deformJetPoly` ($\bar{f} =
  f(u, \hat{L} u, \dots, \hat{L}^n u)$, via canonical `MvPolynomial.differentialAeval`);
* the deformed spatial derivation `deformedSpatialDeriv`
  ($\hat{L} = \partial_x + \sum_\alpha \rho_\alpha(u)\,\partial_{x^\alpha}$) and deformed time
  derivation `deformedTimeDeriv`
  ($\hat{T} = \partial_t + \sum_\alpha \bar{J}_\alpha\,\partial_{x^\alpha}$).

We then establish the commutativity theorem $[\hat{L}, \hat{T}] = 0$ (Proposition 1) and the
deformed chain rule $\hat{T}\bar{f} = \overline{\partial_t f}$ for arbitrary differential
polynomials (Lemma 3).

## Main declarations

* `embedOrderZero`: embeds `MvPolynomial κ R` into `MvPolynomial (κ × ℕ) R` at jet order `0`.
* `jetTotalDerivX`: total spatial derivative $\partial_x$ (`MvPolynomial.differentialDeriv`).
* `jetTotalDerivT`: total evolutionary time derivative $\partial_t$ along
  $u^i_t = F^i$ on `MvPolynomial (κ × ℕ) R`.
* `IsJetConservationLaw`: conservation law condition $\partial_t \rho = \partial_x J$.
* `map_aeval_eq_aeval_derivation` and `map_aeval_eq_sum_pderiv`: chain-rule
  identities for a derivation acting on an evaluated multivariate polynomial.
* `deformJetPoly`: differential evaluation $\bar{f} = f(u, L u, \dots, L^n u)$
  (`MvPolynomial.differentialAeval`).
* `deformedSpatialDeriv` and `deformedTimeDeriv`: deformed operators $\hat{L}$ and $\hat{T}$.
* `deformedTimeDeriv_eq_deformJetPoly_iff`: equivalence between $\hat{T} u^i = \bar{F}^i$ and
  $u^i_t = \bar{F}^i - \sum_\alpha \bar{J}_\alpha u^i_{x^\alpha}$.
* `lie_deformedSpatialDeriv_deformedTimeDeriv_eq_zero`,
  `lie_deformedSpatialDeriv_deformedTimeDeriv_eq_zero_of_aux_eq_zero`, and
  `exists_undeformed_solution_lie_deformedSpatialDeriv_deformedTimeDeriv_ne_zero`: Proposition 1
  (`[\hat{L}, \hat{T}] = 0` for deformed solutions and counterexample for `x^α`-dependent
  undeformed solutions).
* `apply_deformJetPoly_eq_deformJetPoly_jetTotalDerivT` and
  `deformedTimeDeriv_deformJetPoly_eq`: Lemma 3 ($\hat{T}\bar{f} = \overline{\partial_t f}$).

## Source correspondence

* Evolutionary systems, total derivatives, and conservation laws Eq. (1)–(2) (lines 123–144):
  `embedOrderZero`, `jetTotalDerivX`, `jetTotalDerivT`, `IsJetConservationLaw`.
* Deformed operators $\hat{L}, \hat{T}$ and deformed system `\label{eq:def11}` /
  `\label{eq:expldef}` (lines 145–162): `deformJetPoly`, `deformedSpatialDeriv`,
  `deformedTimeDeriv`, `deformedTimeDeriv_eq_deformJetPoly_iff`.
* Proposition 1 (`\label{thm:commTL}`, lines 169–190):
  `deformedTimeDeriv_density_sub_deformedSpatialDeriv_flux_eq_zero`,
  `lie_deformedSpatialDeriv_deformedTimeDeriv_eq_zero`,
  `lie_deformedSpatialDeriv_deformedTimeDeriv_eq_zero_of_aux_eq_zero`,
  `exists_undeformed_solution_lie_deformedSpatialDeriv_deformedTimeDeriv_ne_zero`,
  `exists_deformed_solution_lie_deformedSpatialDeriv_deformedTimeDeriv_eq_zero`.
* Lemma 3 (`\label{thm:mainlemma}`, lines 228–259): `apply_deformJetPoly_eq_sum_pderiv`,
  `apply_deformJetPoly_eq_deformJetPoly_jetTotalDerivT`, `deformedTimeDeriv_deformJetPoly_eq`.

## Formalization notes

* In both the Main Theorem (line 163) and Proposition 1 (`\label{thm:commTL}`, line 170), the
  preprint assumes $\{u^i(t, x; x^1, \dots, x^{D-1})\}_{i=1}^N$ is a solution of the *undeformed*
  equation `\eqref{eq:11}` ($u^i_t = F^i$) and concludes $[\hat{L}, \hat{T}] = 0$. In the proof
  (`\eqref{eq:Trho}`, line 176), the authors substitute the *deformed* equation $\hat{T} u^i =
  \bar{F}^i$. If $u^i$ depends nontrivially on $x^\alpha$ and solves the undeformed system
  $u^i_t = F^i$, then $[\hat{L}, \hat{T}]$ does not vanish in general
  (`exists_undeformed_solution_lie_deformedSpatialDeriv_deformedTimeDeriv_ne_zero`). Assuming the
  deformed equation $\hat{T} u^i = \bar{F}^i$ (or assuming $\partial_{x^\alpha} u^i = 0$) yields
  $[\hat{L}, \hat{T}] = 0$ cleanly. See `Papers/arxiv_2305_08449/README.md`
  (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2305_08449

open MvPolynomial Derivation

section JetPolynomials

variable {R κ : Type*} [CommRing R]

/-- Embeds an algebraic polynomial `g : MvPolynomial κ R` in the field components `(u^i)_{i : κ}`
as a differential polynomial of jet order zero in `MvPolynomial (κ × ℕ) R`, sending each
generator `X i` to the order-zero jet coordinate `X (i, 0)`. -/
noncomputable def embedOrderZero : MvPolynomial κ R →ₐ[R] MvPolynomial (κ × ℕ) R :=
  MvPolynomial.rename (fun i : κ ↦ (i, (0 : ℕ)))

theorem embedOrderZero_def :
    embedOrderZero (R := R) (κ := κ) = MvPolynomial.rename (fun i : κ ↦ (i, (0 : ℕ))) :=
  rfl

@[simp]
theorem embedOrderZero_X (i : κ) :
    embedOrderZero (X i : MvPolynomial κ R) = X (i, 0) :=
  rename_X _ i

/-- Embedding an order-zero constant polynomial preserves the constant. -/
theorem embedOrderZero_C (r : R) :
    embedOrderZero (C r : MvPolynomial κ R) = C r :=
  rename_C _ r

@[simp]
theorem aeval_embedOrderZero {A : Type*} [CommRing A] [Algebra R A]
    (v : κ × ℕ → A) (g : MvPolynomial κ R) :
    aeval v (embedOrderZero g) = aeval (fun i ↦ v (i, 0)) g := by
  simp [embedOrderZero_def, aeval_rename, Function.comp_def]

/-- The formal total spatial derivative operator `∂_x` on the differential polynomial ring
`MvPolynomial (κ × ℕ) R`, reusing canonical `MvPolynomial.differentialDeriv R κ`. -/
noncomputable abbrev jetTotalDerivX :
    Derivation R (MvPolynomial (κ × ℕ) R) (MvPolynomial (κ × ℕ) R) :=
  MvPolynomial.differentialDeriv R κ

theorem jetTotalDerivX_def :
    jetTotalDerivX (R := R) (κ := κ) = MvPolynomial.differentialDeriv R κ :=
  rfl

theorem jetTotalDerivX_X (i : κ) (p : ℕ) :
    jetTotalDerivX (X (i, p) : MvPolynomial (κ × ℕ) R) = X (i, p + 1) :=
  MvPolynomial.differentialDeriv_X R κ (i, p)

theorem iterate_jetTotalDerivX_X (k : ℕ) (i : κ) (p : ℕ) :
    (jetTotalDerivX (R := R) (κ := κ))^[k] (X (i, p)) = X (i, p + k) :=
  MvPolynomial.iterate_differentialDeriv_X R κ k (i, p)

private theorem derivation_eq_sum_pderiv_of_mem_supported {σ : Type*}
    (D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) (S : Finset σ)
    {f : MvPolynomial σ R} (hf : f ∈ supported R (↑S : Set σ)) :
    D f = ∑ s ∈ S, pderiv s f * D (X s) := by
  classical
  induction hf using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with ⟨s, hs, rfl⟩
    have hsS : s ∈ S := hs
    rw [Finset.sum_eq_single s]
    · simp
    · intro b _ hb
      rw [pderiv_X_of_ne (Ne.symm hb), zero_mul]
    · intro hs'
      exact (hs' hsS).elim
  | algebraMap r =>
    simp
  | add p q _ _ hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul p q _ _ hp hq =>
    simp only [Derivation.leibniz, smul_eq_mul, hp, hq, add_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring

private theorem derivation_eq_sum_pderiv {σ : Type*}
    (D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) (f : MvPolynomial σ R) :
    D f = ∑ s ∈ f.vars, pderiv s f * D (X s) :=
  derivation_eq_sum_pderiv_of_mem_supported D f.vars f.mem_supported_vars

/-- Explicit coordinate expansion of the total spatial derivative `∂_x` on differential polynomials:
`∂_x f = ∑_{(i, p) ∈ f.vars} (∂f / ∂u^i_{xp}) u^i_{x(p+1)}`. -/
theorem jetTotalDerivX_eq_sum_pderiv (f : MvPolynomial (κ × ℕ) R) :
    jetTotalDerivX f = ∑ ip ∈ f.vars, pderiv ip f * X (ip.1, ip.2 + 1) := by
  rw [jetTotalDerivX_def, MvPolynomial.differentialDeriv_eq_sum_vars_pderiv]
  refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- The formal total evolutionary time derivative operator `∂_t` on `MvPolynomial (κ × ℕ) R` along
the `(1+1)`-dimensional evolutionary system `u^i_t = F^i(u, u_x, …, u_{xn})`, defined as the unique
`R`-derivation sending each jet coordinate `X (i, p)` to `(∂_x)^p (F i)`. -/
noncomputable def jetTotalDerivT (F : κ → MvPolynomial (κ × ℕ) R) :
    Derivation R (MvPolynomial (κ × ℕ) R) (MvPolynomial (κ × ℕ) R) :=
  MvPolynomial.mkDerivation R (fun ip : κ × ℕ ↦ (jetTotalDerivX)^[ip.2] (F ip.1))

theorem jetTotalDerivT_def (F : κ → MvPolynomial (κ × ℕ) R) :
    jetTotalDerivT F =
      MvPolynomial.mkDerivation R (fun ip : κ × ℕ ↦ (jetTotalDerivX)^[ip.2] (F ip.1)) :=
  rfl

@[simp]
theorem jetTotalDerivT_X (F : κ → MvPolynomial (κ × ℕ) R) (i : κ) (p : ℕ) :
    jetTotalDerivT F (X (i, p)) = (jetTotalDerivX)^[p] (F i) := by
  simp [jetTotalDerivT_def]

/-- The evolutionary time derivative `∂_t` sends the order-zero coordinate `u^i` to `F^i`. -/
theorem jetTotalDerivT_X_zero (F : κ → MvPolynomial (κ × ℕ) R) (i : κ) :
    jetTotalDerivT F (X (i, 0)) = F i := by
  simp [jetTotalDerivT_def]

/-- Explicit chain-rule expansion of the total evolutionary time derivative `∂_t` along
`u^i_t = F^i`:
`∂_t f = ∑_{(i, p) ∈ f.vars} (∂f / ∂u^i_{xp}) ∂_x^p F^i`. -/
theorem jetTotalDerivT_eq_sum_pderiv
    (F : κ → MvPolynomial (κ × ℕ) R) (f : MvPolynomial (κ × ℕ) R) :
    jetTotalDerivT F f = ∑ ip ∈ f.vars, pderiv ip f * (jetTotalDerivX)^[ip.2] (F ip.1) := by
  rw [derivation_eq_sum_pderiv (jetTotalDerivT F) f]
  refine Finset.sum_congr rfl fun ⟨i, p⟩ _ ↦ ?_
  rw [jetTotalDerivT_X]

private theorem jetTotalDerivT_embedOrderZero_of_mem_supported
    (F : κ → MvPolynomial (κ × ℕ) R) (S : Finset κ)
    {ρ : MvPolynomial κ R} (hρ : ρ ∈ supported R (↑S : Set κ)) :
    jetTotalDerivT F (embedOrderZero ρ) =
      ∑ i ∈ S, embedOrderZero (pderiv i ρ) * F i := by
  classical
  induction hρ using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with ⟨i, hi, rfl⟩
    have hiS : i ∈ S := hi
    rw [embedOrderZero_X, jetTotalDerivT_X_zero, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [pderiv_X_of_ne (Ne.symm hj), map_zero, zero_mul]
    · intro hi'
      exact (hi' hiS).elim
  | algebraMap r =>
    simp
  | add p q _ _ hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul p q _ _ hp hq =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hp, hq, map_add, add_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- For an order-zero polynomial `ρ : MvPolynomial κ R` depending only on the field variables `u^i`,
the formal evolutionary time derivative expands as `∂_t ρ = ∑_{i ∈ ρ.vars} (∂ρ / ∂u^i) F^i`. -/
theorem jetTotalDerivT_embedOrderZero
    (F : κ → MvPolynomial (κ × ℕ) R) (ρ : MvPolynomial κ R) :
    jetTotalDerivT F (embedOrderZero ρ) =
      ∑ i ∈ ρ.vars, embedOrderZero (pderiv i ρ) * F i :=
  jetTotalDerivT_embedOrderZero_of_mem_supported F ρ.vars ρ.mem_supported_vars

/-- A pair `(ρ, J)` consisting of an order-zero density `ρ : MvPolynomial κ R` (depending only on
the field variables `u^i`) and a differential polynomial flux `J : MvPolynomial (κ × ℕ) R` is a
conservation law for the `(1+1)`-dimensional evolutionary system `u^i_t = F^i` if
`∂_t ρ = ∂_x J` in the differential polynomial ring `MvPolynomial (κ × ℕ) R`. -/
def IsJetConservationLaw (F : κ → MvPolynomial (κ × ℕ) R)
    (ρ : MvPolynomial κ R) (J : MvPolynomial (κ × ℕ) R) : Prop :=
  jetTotalDerivT F (embedOrderZero ρ) = jetTotalDerivX J

theorem isJetConservationLaw_def (F : κ → MvPolynomial (κ × ℕ) R)
    (ρ : MvPolynomial κ R) (J : MvPolynomial (κ × ℕ) R) :
    IsJetConservationLaw F ρ J = (jetTotalDerivT F (embedOrderZero ρ) = jetTotalDerivX J) :=
  rfl

@[simp, grind =]
theorem isJetConservationLaw_iff (F : κ → MvPolynomial (κ × ℕ) R)
    (ρ : MvPolynomial κ R) (J : MvPolynomial (κ × ℕ) R) :
    IsJetConservationLaw F ρ J ↔ jetTotalDerivT F (embedOrderZero ρ) = jetTotalDerivX J :=
  Iff.rfl

end JetPolynomials

section DeformedOperators

variable {R A κ ι σ : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- **Chain rule for derivations and polynomial evaluation**: if `D : Derivation R A A` and
`d : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)` satisfy `D (v s) = aeval v (d (X s))`
on every generator `X s`, then `D (aeval v f) = aeval v (d f)` for every multivariate polynomial
`f : MvPolynomial σ R`. -/
theorem map_aeval_eq_aeval_derivation (D : Derivation R A A) (v : σ → A)
    (d : Derivation R (MvPolynomial σ R) (MvPolynomial σ R))
    (hv : ∀ s, D (v s) = MvPolynomial.aeval v (d (MvPolynomial.X s)))
    (f : MvPolynomial σ R) :
    D (MvPolynomial.aeval v f) = MvPolynomial.aeval v (d f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p s hp =>
    simp only [map_mul, Derivation.leibniz, MvPolynomial.aeval_X, smul_eq_mul, hp, hv s, map_add]

private theorem map_aeval_eq_sum_pderiv_of_mem_supported (D : Derivation R A A) (v : σ → A)
    (S : Finset σ) {f : MvPolynomial σ R} (hf : f ∈ MvPolynomial.supported R (↑S : Set σ)) :
    D (MvPolynomial.aeval v f) =
      ∑ s ∈ S, MvPolynomial.aeval v (MvPolynomial.pderiv s f) * D (v s) := by
  classical
  induction hf using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with ⟨s, hs, rfl⟩
    have hsS : s ∈ S := hs
    rw [MvPolynomial.aeval_X, Finset.sum_eq_single s]
    · simp
    · intro b _ hb
      rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hb), map_zero, zero_mul]
    · intro hs'
      exact (hs' hsS).elim
  | algebraMap r =>
    simp [Algebra.algebraMap_eq_smul_one]
  | add p q _ _ hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul p q _ _ hp hq =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hp, hq, map_add,
      add_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring

/-- **Coordinate chain rule for derivations acting on evaluated multivariate polynomials**:
`D (aeval v f) = ∑_{s ∈ f.vars} aeval v (∂f / ∂X_s) * D (v s)`. -/
theorem map_aeval_eq_sum_pderiv (D : Derivation R A A) (v : σ → A)
    (f : MvPolynomial σ R) :
    D (MvPolynomial.aeval v f) =
      ∑ s ∈ f.vars, MvPolynomial.aeval v (MvPolynomial.pderiv s f) * D (v s) :=
  map_aeval_eq_sum_pderiv_of_mem_supported D v f.vars f.mem_supported_vars

/-- Evaluation of a differential polynomial `f : MvPolynomial (κ × ℕ) R` along a tuple of fields
`u : κ → A` and a spatial derivation `L : Derivation R A A`, substituting `L^[p] (u i)` for each
jet coordinate `X (i, p)`. When `L` is the deformed spatial operator `L̂`, this produces the
deformed differential polynomial `f̄ = f(u, L̂ u, …, L̂^n u)`. -/
noncomputable abbrev deformJetPoly (L : Derivation R A A) (u : κ → A) :
    MvPolynomial (κ × ℕ) R →ₐ[R] A :=
  MvPolynomial.differentialAeval L u

theorem deformJetPoly_def (L : Derivation R A A) (u : κ → A) :
    deformJetPoly L u = MvPolynomial.differentialAeval L u :=
  rfl

theorem deformJetPoly_X (L : Derivation R A A) (u : κ → A) (i : κ) (p : ℕ) :
    deformJetPoly L u (MvPolynomial.X (i, p)) = L^[p] (u i) :=
  MvPolynomial.differentialAeval_X L u (i, p)

/-- Evaluating a deformed differential polynomial on the order-zero coordinate `u^i` yields
`u i`. -/
theorem deformJetPoly_X_zero (L : Derivation R A A) (u : κ → A) (i : κ) :
    deformJetPoly L u (MvPolynomial.X (i, 0)) = u i :=
  MvPolynomial.differentialAeval_X L u (i, 0)

/-- Evaluating a deformed differential polynomial on a scalar constant `C r` yields
`algebraMap R A r`. -/
theorem deformJetPoly_C (L : Derivation R A A) (u : κ → A) (r : R) :
    deformJetPoly L u (C r) = algebraMap R A r :=
  MvPolynomial.differentialAeval_C L u r

@[simp]
theorem deformJetPoly_embedOrderZero (L : Derivation R A A) (u : κ → A) (g : MvPolynomial κ R) :
    deformJetPoly L u (embedOrderZero g) = aeval u g := by
  simp [deformJetPoly_def, differentialAeval_def]

/-- Applying the spatial derivation `L` to the deformed evaluation `deformJetPoly L u f` coincides
with evaluating the formal total spatial derivative `jetTotalDerivX f` along `(L, u)`:
`L f̄ = (∂_x f)̄`. -/
theorem apply_deformJetPoly (L : Derivation R A A) (u : κ → A) (f : MvPolynomial (κ × ℕ) R) :
    L (deformJetPoly L u f) = deformJetPoly L u (jetTotalDerivX f) :=
  (MvPolynomial.differentialAeval_differentialDeriv L u f).symm

/-- Iterated application of `L` to `deformJetPoly L u f` corresponds to iterating the formal total
spatial derivative `jetTotalDerivX`: `L^[k] f̄ = (∂_x^k f)̄`. -/
theorem iterate_apply_deformJetPoly (L : Derivation R A A) (u : κ → A) (k : ℕ)
    (f : MvPolynomial (κ × ℕ) R) :
    L^[k] (deformJetPoly L u f) = deformJetPoly L u ((jetTotalDerivX)^[k] f) :=
  (MvPolynomial.differentialAeval_iterate_differentialDeriv L u k f).symm

/-- The deformed spatial derivative operator `L̂ = ∂_x + ∑_α ρ_α(u) ∂_{x^α}` of the deformation
algorithm, constructed from the base spatial derivation `dx`, the auxiliary spatial derivations
`daux : ι → Derivation R A A`, the order-zero conserved densities `ρ : ι → MvPolynomial κ R`,
and the field tuple `u : κ → A`. -/
noncomputable def deformedSpatialDeriv [Fintype ι] (dx : Derivation R A A)
    (daux : ι → Derivation R A A) (ρ : ι → MvPolynomial κ R) (u : κ → A) :
    Derivation R A A :=
  dx + ∑ α : ι, (aeval u (ρ α)) • daux α

theorem deformedSpatialDeriv_def [Fintype ι] (dx : Derivation R A A)
    (daux : ι → Derivation R A A) (ρ : ι → MvPolynomial κ R) (u : κ → A) :
    deformedSpatialDeriv dx daux ρ u = dx + ∑ α : ι, (aeval u (ρ α)) • daux α :=
  rfl

@[simp]
theorem deformedSpatialDeriv_apply [Fintype ι] (dx : Derivation R A A)
    (daux : ι → Derivation R A A) (ρ : ι → MvPolynomial κ R) (u : κ → A) (a : A) :
    deformedSpatialDeriv dx daux ρ u a =
      dx a + ∑ α : ι, aeval u (ρ α) * daux α a := by
  simp [deformedSpatialDeriv_def]

/-- The deformed time derivative operator `T̂ = ∂_t + ∑_α J̄_α ∂_{x^α}` of the deformation
algorithm, where `J̄_α = J_α(u, L̂ u, …, L̂^n u)` is the `α`-th conserved flux evaluated along the
deformed spatial derivation `L̂ = deformedSpatialDeriv dx daux ρ u`. -/
noncomputable def deformedTimeDeriv [Fintype ι] (dt dx : Derivation R A A)
    (daux : ι → Derivation R A A) (ρ : ι → MvPolynomial κ R)
    (J : ι → MvPolynomial (κ × ℕ) R) (u : κ → A) :
    Derivation R A A :=
  dt + ∑ α : ι, (deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (J α)) • daux α

theorem deformedTimeDeriv_def [Fintype ι] (dt dx : Derivation R A A)
    (daux : ι → Derivation R A A) (ρ : ι → MvPolynomial κ R)
    (J : ι → MvPolynomial (κ × ℕ) R) (u : κ → A) :
    deformedTimeDeriv dt dx daux ρ J u =
      dt + ∑ α : ι, (deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (J α)) • daux α :=
  rfl

@[simp]
theorem deformedTimeDeriv_apply [Fintype ι] (dt dx : Derivation R A A)
    (daux : ι → Derivation R A A) (ρ : ι → MvPolynomial κ R)
    (J : ι → MvPolynomial (κ × ℕ) R) (u : κ → A) (a : A) :
    deformedTimeDeriv dt dx daux ρ J u a =
      dt a + ∑ α : ι, deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (J α) * daux α a := by
  simp [deformedTimeDeriv_def]

/-- Equivalence between the operator form `T̂ u^i = F̄^i` of the deformed `(D+1)`-dimensional
system and its explicit evolutionary form `∂_t u^i = F̄^i - ∑_α J̄_α ∂_{x^α} u^i`. -/
theorem deformedTimeDeriv_eq_deformJetPoly_iff [Fintype ι] (dt dx : Derivation R A A)
    (daux : ι → Derivation R A A) (ρ : ι → MvPolynomial κ R)
    (J : ι → MvPolynomial (κ × ℕ) R) (F : κ → MvPolynomial (κ × ℕ) R) (u : κ → A) (i : κ) :
    deformedTimeDeriv dt dx daux ρ J u (u i) =
        deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (F i) ↔
      dt (u i) =
        deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (F i) -
          ∑ α : ι, deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (J α) * daux α (u i) := by
  rw [deformedTimeDeriv_apply, eq_sub_iff_add_eq]

/-- General commutator identity for first-order deformations of pairwise commuting derivations:
if `dx`, `dt`, and `daux α` pairwise commute, then for any coefficient families `a, b : ι → A`,
`[dx + ∑_α a_α daux_α, dt + ∑_β b_β daux_β] =
  ∑_β ((dx + ∑_α a_α daux_α)(b_β) - (dt + ∑_α b_α daux_α)(a_β)) daux_β`. -/
theorem lie_add_sum_smul_eq_sum [Fintype ι] (dx dt : Derivation R A A)
    (daux : ι → Derivation R A A) (a b : ι → A)
    (hxt : ⁅dx, dt⁆ = 0)
    (hxaux : ∀ α, ⁅dx, daux α⁆ = 0)
    (htaux : ∀ α, ⁅dt, daux α⁆ = 0)
    (haux : ∀ α β, ⁅daux α, daux β⁆ = 0) :
    ⁅dx + ∑ α, a α • daux α, dt + ∑ β, b β • daux β⁆ =
      ∑ β : ι, ((dx + ∑ α, a α • daux α) (b β) - (dt + ∑ α, b α • daux α) (a β)) • daux β := by
  have hxt_eq (x : A) : dx (dt x) = dt (dx x) :=
    sub_eq_zero.mp (Derivation.congr_fun hxt x)
  have hxaux_eq (α : ι) (x : A) : dx (daux α x) = daux α (dx x) :=
    sub_eq_zero.mp (Derivation.congr_fun (hxaux α) x)
  have htaux_eq (α : ι) (x : A) : dt (daux α x) = daux α (dt x) :=
    sub_eq_zero.mp (Derivation.congr_fun (htaux α) x)
  have haux_eq (α β : ι) (x : A) : daux α (daux β x) = daux β (daux α x) :=
    sub_eq_zero.mp (Derivation.congr_fun (haux α β) x)
  ext x
  simp only [Derivation.commutator_apply, add_apply, sum_apply, smul_apply, smul_eq_mul, map_add,
    map_sum, Derivation.leibniz, Finset.sum_mul, sub_mul, add_mul, mul_add, hxt_eq, hxaux_eq,
    htaux_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hswap :
      ∑ β : ι, ∑ α : ι, a α * (b β * daux α (daux β x)) =
        ∑ β : ι, ∑ α : ι, b α * (a β * daux α (daux β x)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    rw [haux_eq α β x]
    ring
  have hmul1 (β : ι) : daux β x * dx (b β) = dx (b β) * daux β x := mul_comm _ _
  have hmul2 (β : ι) : daux β x * dt (a β) = dt (a β) * daux β x := mul_comm _ _
  have hmul3 (β α : ι) : a α * (daux β x * daux α (b β)) = a α * daux α (b β) * daux β x := by
    ring
  have hmul4 (β α : ι) : b α * (daux β x * daux α (a β)) = b α * daux α (a β) * daux β x := by
    ring
  rw [hswap]
  simp only [hmul1, hmul2, hmul3, hmul4]
  ring

/-- For pairwise commuting base derivations `dx`, `dt`, `daux α`, the Lie bracket of the deformed
operators `L̂ = deformedSpatialDeriv dx daux ρ u` and `T̂ = deformedTimeDeriv dt dx daux ρ J u`
expands as `[L̂, T̂] = ∑_β (L̂ J̄_β - T̂ (ρ_β(u))) ∂_{x^β}`. -/
theorem lie_deformedSpatialDeriv_deformedTimeDeriv_eq_sum [Fintype ι]
    (dt dx : Derivation R A A) (daux : ι → Derivation R A A)
    (ρ : ι → MvPolynomial κ R) (J : ι → MvPolynomial (κ × ℕ) R) (u : κ → A)
    (hxt : ⁅dx, dt⁆ = 0)
    (hxaux : ∀ α, ⁅dx, daux α⁆ = 0)
    (htaux : ∀ α, ⁅dt, daux α⁆ = 0)
    (haux : ∀ α β, ⁅daux α, daux β⁆ = 0) :
    ⁅deformedSpatialDeriv dx daux ρ u, deformedTimeDeriv dt dx daux ρ J u⁆ =
      ∑ β : ι,
        (deformedSpatialDeriv dx daux ρ u
            (deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (J β)) -
          deformedTimeDeriv dt dx daux ρ J u (aeval u (ρ β))) • daux β :=
  lie_add_sum_smul_eq_sum dx dt daux _ _ hxt hxaux htaux haux

/-- For any derivation `T : Derivation R A A`, spatial derivation `L : Derivation R A A`, and field
tuple `u : κ → A` satisfying `T (u i) = deformJetPoly L u (F i)` for all `i : κ`, the action of
`T` on an evaluated order-zero density `aeval u ρ` equals the deformed evaluation of the formal
evolutionary time derivative `jetTotalDerivT F (embedOrderZero ρ)`. -/
theorem apply_aeval_density_eq_deformJetPoly_jetTotalDerivT
    {T L : Derivation R A A} {F : κ → MvPolynomial (κ × ℕ) R} {u : κ → A}
    (hu : ∀ i, T (u i) = deformJetPoly L u (F i)) (ρ : MvPolynomial κ R) :
    T (aeval u ρ) =
      deformJetPoly L u (jetTotalDerivT F (embedOrderZero ρ)) := by
  induction ρ using induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Derivation.leibniz, aeval_X, embedOrderZero_X,
      deformJetPoly_X_zero, jetTotalDerivT_X_zero, smul_eq_mul, hp, hu i, map_add,
      deformJetPoly_embedOrderZero]

/-- For any field tuple `u : κ → A` satisfying the deformed system `T̂ u^i = F̄^i`, the deformed
time derivative `T̂` acting on an order-zero density `σ(u)` equals the deformed evaluation of the
formal time derivative `∂_t σ`: `T̂(σ(u)) = (∂_t σ)̄`. -/
theorem deformedTimeDeriv_aeval_density_eq [Fintype ι]
    (dt dx : Derivation R A A) (daux : ι → Derivation R A A)
    (ρ : ι → MvPolynomial κ R) (J : ι → MvPolynomial (κ × ℕ) R)
    (F : κ → MvPolynomial (κ × ℕ) R) (u : κ → A)
    (hu : ∀ i, deformedTimeDeriv dt dx daux ρ J u (u i) =
      deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (F i))
    (σ : MvPolynomial κ R) :
    deformedTimeDeriv dt dx daux ρ J u (aeval u σ) =
      deformJetPoly (deformedSpatialDeriv dx daux ρ u) u
        (jetTotalDerivT F (embedOrderZero σ)) :=
  apply_aeval_density_eq_deformJetPoly_jetTotalDerivT hu σ

/-- For a solution `u : κ → A` of the deformed system `T̂ u^i = F̄^i`, the deformed conservation-law
defect `T̂(ρ_α(u)) - L̂ J̄_α` equals the deformed evaluation of `∂_t ρ_α - ∂_x J_α`. -/
theorem deformedTimeDeriv_density_sub_deformedSpatialDeriv_flux_eq [Fintype ι]
    (dt dx : Derivation R A A) (daux : ι → Derivation R A A)
    (ρ : ι → MvPolynomial κ R) (J : ι → MvPolynomial (κ × ℕ) R)
    (F : κ → MvPolynomial (κ × ℕ) R) (u : κ → A)
    (hu : ∀ i, deformedTimeDeriv dt dx daux ρ J u (u i) =
      deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (F i))
    (α : ι) :
    deformedTimeDeriv dt dx daux ρ J u (aeval u (ρ α)) -
        deformedSpatialDeriv dx daux ρ u
          (deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (J α)) =
      deformJetPoly (deformedSpatialDeriv dx daux ρ u) u
        (jetTotalDerivT F (embedOrderZero (ρ α)) -
          jetTotalDerivX (J α)) := by
  rw [deformedTimeDeriv_aeval_density_eq dt dx daux ρ J F u hu (ρ α),
    apply_deformJetPoly, map_sub]

/-- If `(ρ α, J α)` is a conservation law for the `(1+1)`-dimensional evolutionary system
`u^i_t = F^i` and `u : κ → A` satisfies the deformed system `T̂ u^i = F̄^i`, then the deformed
conservation law `T̂(ρ_α(u)) - L̂ J̄_α = 0` holds. -/
theorem deformedTimeDeriv_density_sub_deformedSpatialDeriv_flux_eq_zero [Fintype ι]
    (dt dx : Derivation R A A) (daux : ι → Derivation R A A)
    (ρ : ι → MvPolynomial κ R) (J : ι → MvPolynomial (κ × ℕ) R)
    (F : κ → MvPolynomial (κ × ℕ) R) (u : κ → A)
    (hu : ∀ i, deformedTimeDeriv dt dx daux ρ J u (u i) =
      deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (F i))
    {α : ι} (hcons : IsJetConservationLaw F (ρ α) (J α)) :
    deformedTimeDeriv dt dx daux ρ J u (aeval u (ρ α)) -
      deformedSpatialDeriv dx daux ρ u
        (deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (J α)) = 0 := by
  rw [deformedTimeDeriv_density_sub_deformedSpatialDeriv_flux_eq dt dx daux ρ J F u hu α,
    hcons, sub_self, map_zero]

/-- **Commutativity of the deformed spatial and time derivations**: if `dx`, `dt`, and `daux α`
pairwise commute, `(ρ α, J α)` are conservation laws for the `(1+1)`-dimensional evolutionary
system `u^i_t = F^i`, and `u : κ → A` satisfies the deformed system `T̂ u^i = F̄^i`, then the
deformed spatial and time derivations commute: `[L̂, T̂] = 0`. -/
theorem lie_deformedSpatialDeriv_deformedTimeDeriv_eq_zero [Fintype ι]
    (dt dx : Derivation R A A) (daux : ι → Derivation R A A)
    (ρ : ι → MvPolynomial κ R) (J : ι → MvPolynomial (κ × ℕ) R)
    (F : κ → MvPolynomial (κ × ℕ) R) (u : κ → A)
    (hxt : ⁅dx, dt⁆ = 0)
    (hxaux : ∀ α, ⁅dx, daux α⁆ = 0)
    (htaux : ∀ α, ⁅dt, daux α⁆ = 0)
    (haux : ∀ α β, ⁅daux α, daux β⁆ = 0)
    (hcons : ∀ α, IsJetConservationLaw F (ρ α) (J α))
    (hu : ∀ i, deformedTimeDeriv dt dx daux ρ J u (u i) =
      deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (F i)) :
    ⁅deformedSpatialDeriv dx daux ρ u, deformedTimeDeriv dt dx daux ρ J u⁆ = 0 := by
  rw [lie_deformedSpatialDeriv_deformedTimeDeriv_eq_sum dt dx daux ρ J u hxt hxaux htaux haux]
  refine Finset.sum_eq_zero fun β _ ↦ ?_
  rw [← neg_sub,
    deformedTimeDeriv_density_sub_deformedSpatialDeriv_flux_eq_zero dt dx daux ρ J F u hu
      (hcons β),
    neg_zero, zero_smul]

/-- If two derivations `L, T : Derivation R A A` commute (`⁅L, T⁆ = 0`), then `T` commutes with
every iterate `L^[p]`. -/
theorem commute_iterate_of_lie_eq_zero {L T : Derivation R A A} (hLT : ⁅L, T⁆ = 0)
    (p : ℕ) (a : A) :
    T (L^[p] a) = L^[p] (T a) := by
  have hcomm : Function.Commute T L := fun x ↦
    (sub_eq_zero.mp (Derivation.congr_fun hLT x)).symm
  exact (hcomm.iterate_right p) a

/-- If `dx` commutes with every auxiliary derivation `daux α` and the fields `u i` are independent
of the auxiliary variables (`daux α (u i) = 0`), then evaluating any differential polynomial `f`
along the deformed spatial derivation `L̂ = deformedSpatialDeriv dx daux ρ u` coincides with its
undeformed evaluation along `dx`. -/
theorem deformJetPoly_deformedSpatialDeriv_eq_of_aux_eq_zero [Fintype ι]
    (dx : Derivation R A A) (daux : ι → Derivation R A A)
    (ρ : ι → MvPolynomial κ R) (u : κ → A)
    (hxaux : ∀ α, ⁅dx, daux α⁆ = 0)
    (haux_u : ∀ α i, daux α (u i) = 0)
    (f : MvPolynomial (κ × ℕ) R) :
    deformJetPoly (deformedSpatialDeriv dx daux ρ u) u f = deformJetPoly dx u f := by
  have hiter (p : ℕ) (i : κ) :
      (deformedSpatialDeriv dx daux ρ u)^[p] (u i) = dx^[p] (u i) := by
    induction p with
    | zero => rfl
    | succ p ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        deformedSpatialDeriv_apply]
      have hzero : ∑ α : ι, aeval u (ρ α) * daux α (dx^[p] (u i)) = 0 := by
        refine Finset.sum_eq_zero fun α _ ↦ ?_
        rw [commute_iterate_of_lie_eq_zero (hxaux α) p (u i), haux_u α i,
          Function.iterate_fixed (map_zero dx) p, mul_zero]
      rw [hzero, add_zero]
  simp only [deformJetPoly_def, differentialAeval_def, hiter]

/-- **Commutativity of the deformed operators for auxiliary-independent solutions of the undeformed
equation**: if `u : κ → A` satisfies `daux α (u i) = 0` and solves the undeformed
`(1+1)`-dimensional evolutionary system `dt (u i) = deformJetPoly dx u (F i)`, then the deformed
operators `L̂` and `T̂` commute: `[L̂, T̂] = 0`. -/
theorem lie_deformedSpatialDeriv_deformedTimeDeriv_eq_zero_of_aux_eq_zero [Fintype ι]
    (dt dx : Derivation R A A) (daux : ι → Derivation R A A)
    (ρ : ι → MvPolynomial κ R) (J : ι → MvPolynomial (κ × ℕ) R)
    (F : κ → MvPolynomial (κ × ℕ) R) (u : κ → A)
    (hxt : ⁅dx, dt⁆ = 0)
    (hxaux : ∀ α, ⁅dx, daux α⁆ = 0)
    (htaux : ∀ α, ⁅dt, daux α⁆ = 0)
    (haux : ∀ α β, ⁅daux α, daux β⁆ = 0)
    (hcons : ∀ α, IsJetConservationLaw F (ρ α) (J α))
    (haux_u : ∀ α i, daux α (u i) = 0)
    (hu : ∀ i, dt (u i) = deformJetPoly dx u (F i)) :
    ⁅deformedSpatialDeriv dx daux ρ u, deformedTimeDeriv dt dx daux ρ J u⁆ = 0 := by
  refine lie_deformedSpatialDeriv_deformedTimeDeriv_eq_zero
    dt dx daux ρ J F u hxt hxaux htaux haux hcons fun i ↦ ?_
  rw [deformedTimeDeriv_apply,
    deformJetPoly_deformedSpatialDeriv_eq_of_aux_eq_zero dx daux ρ u hxaux haux_u (F i),
    ← hu i]
  have hzero :
      ∑ α : ι, deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (J α) * daux α (u i) = 0 := by
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [haux_u α i, mul_zero]
  rw [hzero, add_zero]

/-- **Non-commutativity of the deformed operators for an auxiliary-dependent solution of the
undeformed system**: for the `(1+1)`-dimensional linear dispersive equation $u_t = u_{xxx}$
(`F () = X ((), 3)`) with conserved density $\rho(u) = u$ (`ρ () = X ()`) and flux $J = u_{xx}$
(`J () = X ((), 2)`), the field $u(t, x, x^1) = (x^1)^2$ on `A = MvPolynomial (Fin 3) ℚ` satisfies
the undeformed equation $\partial_t u = 0 = \partial_x^3 u$, yet the deformed operators $\hat{L}$
and $\hat{T}$ do not commute ($[\hat{L}, \hat{T}] \neq 0$). -/
theorem exists_undeformed_solution_lie_deformedSpatialDeriv_deformedTimeDeriv_ne_zero :
    ∃ (dt dx : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ))
      (daux : Unit → Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ))
      (ρ : Unit → MvPolynomial Unit ℚ)
      (J F : Unit → MvPolynomial (Unit × ℕ) ℚ)
      (u : Unit → MvPolynomial (Fin 3) ℚ),
      ⁅dx, dt⁆ = 0 ∧
      (∀ α, ⁅dx, daux α⁆ = 0) ∧
      (∀ α, ⁅dt, daux α⁆ = 0) ∧
      (∀ α β, ⁅daux α, daux β⁆ = 0) ∧
      (∀ α, IsJetConservationLaw F (ρ α) (J α)) ∧
      (∀ i, dt (u i) = deformJetPoly dx u (F i)) ∧
      ⁅deformedSpatialDeriv dx daux ρ u, deformedTimeDeriv dt dx daux ρ J u⁆ ≠ 0 := by
  have hpcomm (i j : Fin 3) :
      ⁅(pderiv (R := ℚ) i :
          Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ)),
        pderiv (R := ℚ) j⁆ = 0 := by
    apply Derivation.ext
    intro p
    rw [Derivation.commutator_apply, pderiv_comm (R := ℚ) i j p, sub_self]
    rfl
  refine ⟨pderiv 0, pderiv 1, fun _ ↦ pderiv 2,
    fun _ ↦ X (), fun _ ↦ X ((), 2),
    fun _ ↦ X ((), 3), fun _ ↦ X 2 * X 2,
    hpcomm 1 0, fun _ ↦ hpcomm 1 2, fun _ ↦ hpcomm 0 2, fun _ _ ↦ hpcomm 2 2,
    fun _ ↦ ?_, fun _ ↦ ?_, ?_⟩
  · simp [IsJetConservationLaw]
  · simp [Function.iterate_succ_apply']
  · intro hzero
    have hval :=
      congrArg (aeval (fun _ : Fin 3 ↦ (1 : ℚ)))
        (Derivation.congr_fun hzero (X 2))
    revert hval
    simp only [Derivation.commutator_apply, Function.iterate_succ_apply',
      Function.iterate_zero_apply, deformedSpatialDeriv_apply, deformedTimeDeriv_apply,
      deformJetPoly_X, aeval_X, Derivation.leibniz, pderiv_X_self,
      pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0),
      pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1),
      Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, smul_eq_mul,
      Derivation.map_one_eq_zero, zero_apply,
      map_add, map_sub, map_mul, map_one, map_zero]
    norm_num

/-- Chain-rule expansion of a derivation `T` acting on a deformed differential polynomial
`deformJetPoly L u f`:
`T f̄ = ∑_{(i, p) ∈ f.vars} (∂f / ∂u^i_{xp})̄ * T (L^[p] (u i))`. -/
theorem apply_deformJetPoly_eq_sum_pderiv
    (T L : Derivation R A A) (u : κ → A) (f : MvPolynomial (κ × ℕ) R) :
    T (deformJetPoly L u f) =
      ∑ ip ∈ f.vars,
        deformJetPoly L u (pderiv ip f) * T (L^[ip.2] (u ip.1)) :=
  map_aeval_eq_sum_pderiv T (fun ip : κ × ℕ ↦ L^[ip.2] (u ip.1)) f

/-- **Deformed evolutionary chain rule for commuting derivations**: for any commuting derivations
`L, T : Derivation R A A` (`⁅L, T⁆ = 0`) and any field tuple `u : κ → A` satisfying
`T (u i) = deformJetPoly L u (F i)` for all `i : κ`, the action of `T` on the deformed evaluation
`deformJetPoly L u f` of any differential polynomial `f` equals the deformed evaluation of its
formal evolutionary time derivative `jetTotalDerivT F f`:
`T f̄ = (∂_t f)̄`. -/
theorem apply_deformJetPoly_eq_deformJetPoly_jetTotalDerivT
    {T L : Derivation R A A} {F : κ → MvPolynomial (κ × ℕ) R} {u : κ → A}
    (hLT : ⁅L, T⁆ = 0)
    (hu : ∀ i, T (u i) = deformJetPoly L u (F i))
    (f : MvPolynomial (κ × ℕ) R) :
    T (deformJetPoly L u f) = deformJetPoly L u (jetTotalDerivT F f) := by
  refine map_aeval_eq_aeval_derivation T _ (jetTotalDerivT F) (fun ⟨i, p⟩ ↦ ?_) f
  rw [jetTotalDerivT_X, ← differentialAeval_def, ← deformJetPoly_def,
    commute_iterate_of_lie_eq_zero hLT p (u i), hu i, iterate_apply_deformJetPoly]

/-- **Deformed evolutionary chain rule for the deformed operators**: if `dx`, `dt`, and `daux α`
pairwise commute, `(ρ α, J α)` are conservation laws for the `(1+1)`-dimensional system
`u^i_t = F^i`, and `u : κ → A` satisfies the deformed system `T̂ u^i = F̄^i`, then for every
differential polynomial `f : MvPolynomial (κ × ℕ) R`, the deformed time derivative of `f̄` equals
the deformed evaluation of the formal time derivative `∂_t f`:
`T̂ f̄ = (∂_t f)̄`. -/
theorem deformedTimeDeriv_deformJetPoly_eq [Fintype ι]
    (dt dx : Derivation R A A) (daux : ι → Derivation R A A)
    (ρ : ι → MvPolynomial κ R) (J : ι → MvPolynomial (κ × ℕ) R)
    (F : κ → MvPolynomial (κ × ℕ) R) (u : κ → A)
    (hxt : ⁅dx, dt⁆ = 0)
    (hxaux : ∀ α, ⁅dx, daux α⁆ = 0)
    (htaux : ∀ α, ⁅dt, daux α⁆ = 0)
    (haux : ∀ α β, ⁅daux α, daux β⁆ = 0)
    (hcons : ∀ α, IsJetConservationLaw F (ρ α) (J α))
    (hu : ∀ i, deformedTimeDeriv dt dx daux ρ J u (u i) =
      deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (F i))
    (f : MvPolynomial (κ × ℕ) R) :
    deformedTimeDeriv dt dx daux ρ J u
        (deformJetPoly (deformedSpatialDeriv dx daux ρ u) u f) =
      deformJetPoly (deformedSpatialDeriv dx daux ρ u) u
        (jetTotalDerivT F f) :=
  apply_deformJetPoly_eq_deformJetPoly_jetTotalDerivT
    (lie_deformedSpatialDeriv_deformedTimeDeriv_eq_zero
      dt dx daux ρ J F u hxt hxaux htaux haux hcons hu)
    hu f

/-- **Joint non-vacuity witness for Proposition 1 and Lemma 3**: on `A = MvPolynomial (Fin 3) ℚ`
with coordinates `(t, x, y)`, for the
`(1+1)`-dimensional equation `u_t = u_{xxx} + u_x` with non-constant conserved density `ρ(u) = u`
and flux `J = u_{xx} + u`, the genuinely `(2+1)`-dimensional field `u(t, x, y) = t + x + y`
(`∂_t u ≠ 0`, `∂_x u ≠ 0`, `∂_y u ≠ 0`) solves the deformed system `T̂ u = F̄`, whence
`[L̂, T̂] = 0` and `T̂ f̄ = (∂_t f)̄` hold simultaneously. -/
theorem exists_deformed_solution_lie_deformedSpatialDeriv_deformedTimeDeriv_eq_zero :
    ∃ (dt dx : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ))
      (daux : Unit → Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ))
      (ρ : Unit → MvPolynomial Unit ℚ)
      (J F : Unit → MvPolynomial (Unit × ℕ) ℚ)
      (u : Unit → MvPolynomial (Fin 3) ℚ),
      ⁅dx, dt⁆ = 0 ∧
      (∀ α, ⁅dx, daux α⁆ = 0) ∧
      (∀ α, ⁅dt, daux α⁆ = 0) ∧
      (∀ α β, ⁅daux α, daux β⁆ = 0) ∧
      (∀ α, IsJetConservationLaw F (ρ α) (J α)) ∧
      (∀ i, dt (u i) ≠ 0 ∧ dx (u i) ≠ 0 ∧ ∀ α, daux α (u i) ≠ 0) ∧
      (∀ i,
        deformedTimeDeriv dt dx daux ρ J u (u i) =
          deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (F i)) ∧
      ⁅deformedSpatialDeriv dx daux ρ u, deformedTimeDeriv dt dx daux ρ J u⁆ = 0 := by
  have hpcomm (i j : Fin 3) :
      ⁅(pderiv (R := ℚ) i :
          Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ)),
        pderiv (R := ℚ) j⁆ = 0 := by
    apply Derivation.ext
    intro p
    rw [Derivation.commutator_apply, pderiv_comm (R := ℚ) i j p, sub_self]
    rfl
  let dt : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) := pderiv 0
  let dx : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) := pderiv 1
  let dy : Derivation ℚ (MvPolynomial (Fin 3) ℚ) (MvPolynomial (Fin 3) ℚ) := pderiv 2
  let ρ : Unit → MvPolynomial Unit ℚ := fun _ ↦ X ()
  let J : Unit → MvPolynomial (Unit × ℕ) ℚ := fun _ ↦ X ((), 2) + X ((), 0)
  let F : Unit → MvPolynomial (Unit × ℕ) ℚ := fun _ ↦ X ((), 3) + X ((), 1)
  let u₀ : MvPolynomial (Fin 3) ℚ := X 0 + X 1 + X 2
  let u : Unit → MvPolynomial (Fin 3) ℚ := fun _ ↦ u₀
  have hcons : ∀ α, IsJetConservationLaw F (ρ α) (J α) := fun _ ↦ by
    simp [IsJetConservationLaw, ρ, J, F]
  have hLu : deformedSpatialDeriv dx (fun _ ↦ dy) ρ u u₀ = 1 + u₀ := by
    simp [deformedSpatialDeriv_apply, dx, dy, ρ, u, u₀,
      pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1),
      pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1),
      pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2),
      pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2), add_comm]
  have hL1u : deformedSpatialDeriv dx (fun _ ↦ dy) ρ u (1 + u₀) = 1 + u₀ := by
    rw [map_add, Derivation.map_one_eq_zero, zero_add, hLu]
  have hL2 : (deformedSpatialDeriv dx (fun _ ↦ dy) ρ u)^[2] u₀ = 1 + u₀ := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hLu, hL1u]
  have hL3 : (deformedSpatialDeriv dx (fun _ ↦ dy) ρ u)^[3] u₀ = 1 + u₀ := by
    rw [Function.iterate_succ_apply', hL2, hL1u]
  have hu :
      ∀ i,
        deformedTimeDeriv dt dx (fun _ ↦ dy) ρ J u (u i) =
          deformJetPoly (deformedSpatialDeriv dx (fun _ ↦ dy) ρ u) u (F i) := fun i ↦ by
    cases i
    simp only [deformedTimeDeriv_apply, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, map_add, deformJetPoly_X, Function.iterate_zero_apply,
      Function.iterate_one, F, J, u]
    rw [hL2, hL3, hLu]
    have hdt : dt u₀ = 1 := by
      simp [dt, u₀, pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0),
        pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0)]
    have hdy : dy u₀ = 1 := by
      simp [dy, u₀, pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2),
        pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    rw [hdt, hdy, mul_one, add_comm 1 (1 + u₀ + u₀), add_assoc, add_comm u₀ 1]
  refine ⟨dt, dx, fun _ ↦ dy, ρ, J, F, u, hpcomm 1 0, fun _ ↦ hpcomm 1 2,
    fun _ ↦ hpcomm 0 2, fun _ _ ↦ hpcomm 2 2, hcons, ?_, hu,
    lie_deformedSpatialDeriv_deformedTimeDeriv_eq_zero dt dx (fun _ ↦ dy) ρ J F u
      (hpcomm 1 0) (fun _ ↦ hpcomm 1 2) (fun _ ↦ hpcomm 0 2) (fun _ _ ↦ hpcomm 2 2) hcons hu⟩
  intro i
  cases i
  refine ⟨?_, ?_, fun _ ↦ ?_⟩
  · simp [dt, u, u₀, pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0),
      pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0)]
  · simp [dx, u, u₀, pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1),
      pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1)]
  · simp [dy, u, u₀, pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2),
      pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2)]

end DeformedOperators

end Papers.arxiv_2305_08449
