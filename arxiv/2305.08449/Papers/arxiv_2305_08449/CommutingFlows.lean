module

public import Papers.arxiv_2305_08449.DeformationAlgorithm

/-!
# Integrable Hierarchies and Commuting Deformed Flows

This module formalizes Section 3 (*"Integrable hierarchies and commuting flows"*) of Matteo Casati
and Danda Zhang, *"Multidimensional Integrable Deformations of Integrable PDEs"*
(`arXiv:2305.08449v1`).

Given two commuting `(1+1)`-dimensional evolutionary flows
$$u^i_{t_n} = F^i_n(u, u_x, \dots), \qquad u^i_{t_m} = F^i_m(u, u_x, \dots)$$
in an integrable hierarchy and a family of order-zero conserved densities $\rho_\alpha(u)$ with
corresponding fluxes $J_{n\alpha}$ (for the $t_n$-flow) and $J_{m\alpha}$ (for the $t_m$-flow),
the deformation algorithm defines the deformed spatial operator
$\hat{L} = \partial_x + \sum_\alpha \rho_\alpha(u)\,\partial_{x^\alpha}$ and the deformed time
operators
$$\hat{T}_n = \partial_{t_n} + \sum_\alpha \bar{J}_{n\alpha}\,\partial_{x^\alpha}, \qquad
  \hat{T}_m = \partial_{t_m} + \sum_\alpha \bar{J}_{m\alpha}\,\partial_{x^\alpha}.$$
We establish:
* the commutativity of the formal total spatial derivative $\partial_x$ and evolutionary time
  derivative $\partial_t$ on the differential polynomial ring `MvPolynomial (κ × ℕ) R`, and the
  equivalence between the commutativity of two evolutionary time derivations
  $[\partial_{t_n}, \partial_{t_m}] = 0$ and the flow symmetry condition
  $\partial_{t_n} F^i_m = \partial_{t_m} F^i_n$;
* characterization of the kernel of $\partial_x$ on `MvPolynomial (κ × ℕ) R` as the constant
  polynomials (under `[NoZeroSMulDivisors ℕ R]`), and Lemma 6
  ($\partial_{t_n} J_{m\alpha} - \partial_{t_m} J_{n\alpha} = 0$ under the boundary/vacuum
  condition that the constant term vanishes);
* Proposition 5 ($\hat{T}_n \bar{F}^i_m - \hat{T}_m \bar{F}^i_n = 0$, equivalently
  $[\hat{T}_n, \hat{T}_m] u^i = 0$ along solutions of the deformed flows);
* Proposition 7 ($[\partial_{t_m}, \partial_{t_n}] u^i = 0$: the deformed $(D+1)$-dimensional
  evolutionary $t$-flows commute).

## Main declarations

* `lie_jetTotalDerivX_jetTotalDerivT`: the formal total derivatives $\partial_x$ and
  $\partial_t$ commute ($[\partial_x, \partial_t] = 0$).
* `iterate_jetTotalDerivX_jetTotalDerivT`: $(\partial_x)^p$ commutes with $\partial_t$.
* `AreCommutingJetFlows`: symmetry condition $\partial_{t_n} F^i_m =
  \partial_{t_m} F^i_n$ for two `(1+1)`-dimensional evolutionary systems.
* `lie_jetTotalDerivT_eq_zero_iff`: $[\partial_{t_n}, \partial_{t_m}] = 0$ if and only
  if `AreCommutingJetFlows Fn Fm`.
* `jetTotalDerivX_jetTotalDerivT_flux_sub_eq_zero`:
  $\partial_x(\partial_{t_n} J_m - \partial_{t_m} J_n) = 0$ for fluxes of a common conserved
  density $\rho$ along commuting flows.
* `jetTotalDerivX_eq_zero_iff`: $\partial_x g = 0$ if and only if $g$ is a constant
  polynomial $g = C(\mathrm{constantCoeff}(g))$.
* `jetTotalDerivT_flux_sub_eq_zero` and
  `jetTotalDerivT_flux_sub_eq_zero_of_constantCoeff_flow_eq_zero`: Lemma 6
  ($\partial_{t_n} J_m - \partial_{t_m} J_n = 0$).
* `deformedTimeDeriv_flow_sub_eq_zero` and
  `lie_deformedTimeDeriv_apply_eq_zero`: Proposition 5
  ($\hat{T}_n \bar{F}^i_m - \hat{T}_m \bar{F}^i_n = 0$ and $[\hat{T}_n, \hat{T}_m] u^i = 0$).
* `lie_add_sum_smul_timeDeriv_apply` and
  `lie_deformedTimeDeriv_eq_lie_timeDeriv_add_sum`: commutator expansion of
  $[\hat{T}_m, \hat{T}_n]$.
* `deformedTimeDeriv_flux_sub_eq_zero_of_constantCoeff` and `deformedTimeDeriv_flux_sub_eq_zero`:
  deformed flux involution $\hat{T}_m \bar{J}_{n\alpha} - \hat{T}_n \bar{J}_{m\alpha} = 0$.
* `lie_timeDeriv_apply_eq_zero_of_lie_deformedTimeDeriv_eq_zero_of_constantCoeff`,
  `lie_timeDeriv_apply_eq_zero_of_lie_deformedTimeDeriv_eq_zero`,
  `lie_timeDeriv_apply_eq_zero_of_constantCoeff`, and `lie_timeDeriv_apply_eq_zero`:
  Proposition 7 ($[\partial_{t_m}, \partial_{t_n}] u^i = 0$).

## Source correspondence

* Proposition 5 `\label{thm:Tflow}` and Eq. (15) `\label{eq:commflows}` (lines 272–282):
  `AreCommutingJetFlows`, `lie_jetTotalDerivT_eq_zero_iff`,
  `deformedTimeDeriv_flow_sub_eq_zero`, `lie_deformedTimeDeriv_apply_eq_zero`.
* Lemma 6 `\label{thm:lemmacurrent}` (lines 283–295):
  `jetTotalDerivX_jetTotalDerivT_flux_sub_eq_zero`,
  `jetTotalDerivX_eq_zero_iff`,
  `jetTotalDerivT_flux_sub_eq_C_constantCoeff`,
  `jetTotalDerivT_flux_sub_eq_zero`,
  `jetTotalDerivT_flux_sub_eq_zero_of_constantCoeff_flow_eq_zero`.
* Proposition 7 (lines 297–311):
  `lie_add_sum_smul_timeDeriv_apply`,
  `lie_deformedTimeDeriv_eq_lie_timeDeriv_add_sum`,
  `deformedTimeDeriv_flux_sub_eq_zero_of_constantCoeff`,
  `deformedTimeDeriv_flux_sub_eq_zero`,
  `lie_timeDeriv_apply_eq_zero_of_lie_deformedTimeDeriv_eq_zero_of_constantCoeff`,
  `lie_timeDeriv_apply_eq_zero_of_lie_deformedTimeDeriv_eq_zero`,
  `lie_timeDeriv_apply_eq_zero_of_constantCoeff`,
  `lie_timeDeriv_apply_eq_zero`,
  `exists_commuting_deformed_flows_witness`.

## Formalization notes

* None in Section 3: the boundary integration step $\partial_x^{-1}$ in the proof of Lemma 6
  (line 294, *"under the standard hypothesis that $J_{m\alpha}$ vanish at $\pm\infty$"*) is
  captured algebraically on differential polynomials by the vanishing of the constant term
  (`hconst` in `jetTotalDerivT_flux_sub_eq_zero`, or `constantCoeff (Fn i) = 0` and
  `constantCoeff (Fm i) = 0` in
  `jetTotalDerivT_flux_sub_eq_zero_of_constantCoeff_flow_eq_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2305_08449

open MvPolynomial Derivation

section JetFlowCommutativity

variable {R κ : Type*} [CommRing R]

/-- The formal total spatial derivative `∂_x` and the formal total evolutionary time derivative
`∂_t` along `u^i_t = F^i` commute as derivations on `MvPolynomial (κ × ℕ) R`:
`[∂_x, ∂_t] = 0`. -/
theorem lie_jetTotalDerivX_jetTotalDerivT (F : κ → MvPolynomial (κ × ℕ) R) :
    ⁅jetTotalDerivX (R := R) (κ := κ), jetTotalDerivT F⁆ = 0 := by
  refine derivation_ext fun ⟨i, p⟩ ↦ ?_
  rw [Derivation.commutator_apply, jetTotalDerivT_X, jetTotalDerivX_X, jetTotalDerivT_X,
    Function.iterate_succ_apply', sub_self, zero_apply]

/-- Every iterate `(∂_x)^p` of the formal total spatial derivative commutes with the formal total
evolutionary time derivative `∂_t`: `(∂_x)^p (∂_t f) = ∂_t ((∂_x)^p f)`. -/
theorem iterate_jetTotalDerivX_jetTotalDerivT (F : κ → MvPolynomial (κ × ℕ) R) (p : ℕ)
    (f : MvPolynomial (κ × ℕ) R) :
    (jetTotalDerivX)^[p] (jetTotalDerivT F f) =
      jetTotalDerivT F ((jetTotalDerivX)^[p] f) :=
  (commute_iterate_of_lie_eq_zero (lie_jetTotalDerivX_jetTotalDerivT F) p f).symm

/-- Two `(1+1)`-dimensional evolutionary systems `u^i_{t_n} = F^i_n` and `u^i_{t_m} = F^i_m` are
commuting flows in the differential polynomial algebra `MvPolynomial (κ × ℕ) R` if
`∂_{t_n} F^i_m = ∂_{t_m} F^i_n` for every component `i : κ`. -/
def AreCommutingJetFlows (Fn Fm : κ → MvPolynomial (κ × ℕ) R) : Prop :=
  ∀ i : κ, jetTotalDerivT Fn (Fm i) = jetTotalDerivT Fm (Fn i)

theorem areCommutingJetFlows_def (Fn Fm : κ → MvPolynomial (κ × ℕ) R) :
    AreCommutingJetFlows Fn Fm =
      (∀ i : κ, jetTotalDerivT Fn (Fm i) = jetTotalDerivT Fm (Fn i)) :=
  rfl

@[simp, grind =]
theorem areCommutingJetFlows_iff (Fn Fm : κ → MvPolynomial (κ × ℕ) R) :
    AreCommutingJetFlows Fn Fm ↔
      ∀ i : κ, jetTotalDerivT Fn (Fm i) = jetTotalDerivT Fm (Fn i) :=
  Iff.rfl

/-- The commuting flow relation `AreCommutingJetFlows` is symmetric. -/
theorem areCommutingJetFlows_symm {Fn Fm : κ → MvPolynomial (κ × ℕ) R}
    (h : AreCommutingJetFlows Fn Fm) :
    AreCommutingJetFlows Fm Fn :=
  fun i ↦ (h i).symm

/-- Two evolutionary time derivations `∂_{t_n}` and `∂_{t_m}` commute (`[∂_{t_n}, ∂_{t_m}] = 0`)
if and only if their defining evolutionary vector fields `Fn` and `Fm` commute
(`AreCommutingJetFlows Fn Fm`). -/
theorem lie_jetTotalDerivT_eq_zero_iff (Fn Fm : κ → MvPolynomial (κ × ℕ) R) :
    ⁅jetTotalDerivT Fn, jetTotalDerivT Fm⁆ = 0 ↔ AreCommutingJetFlows Fn Fm := by
  constructor
  · intro h i
    have hi := Derivation.congr_fun h (X (i, 0))
    rw [Derivation.commutator_apply, zero_apply, jetTotalDerivT_X_zero,
      jetTotalDerivT_X_zero, sub_eq_zero] at hi
    exact hi
  · intro h
    refine derivation_ext fun ⟨i, p⟩ ↦ ?_
    rw [Derivation.commutator_apply, zero_apply, jetTotalDerivT_X, jetTotalDerivT_X,
      ← iterate_jetTotalDerivX_jetTotalDerivT Fn p (Fm i),
      ← iterate_jetTotalDerivX_jetTotalDerivT Fm p (Fn i),
      h i, sub_self]

/-- If `Fn` and `Fm` are commuting `(1+1)`-dimensional evolutionary flows and `(ρ, Jn)` and
`(ρ, Jm)` are conservation laws for `Fn` and `Fm` respectively with the same conserved density
`ρ`, then `∂_x (∂_{t_n} J_m - ∂_{t_m} J_n) = 0`. -/
theorem jetTotalDerivX_jetTotalDerivT_flux_sub_eq_zero
    {Fn Fm : κ → MvPolynomial (κ × ℕ) R} {ρ : MvPolynomial κ R}
    {Jn Jm : MvPolynomial (κ × ℕ) R}
    (hcomm : AreCommutingJetFlows Fn Fm)
    (hJn : IsJetConservationLaw Fn ρ Jn)
    (hJm : IsJetConservationLaw Fm ρ Jm) :
    jetTotalDerivX (jetTotalDerivT Fn Jm - jetTotalDerivT Fm Jn) = 0 := by
  rw [isJetConservationLaw_iff] at hJn hJm
  have hlie : ⁅jetTotalDerivT Fn, jetTotalDerivT Fm⁆ = 0 :=
    (lie_jetTotalDerivT_eq_zero_iff Fn Fm).mpr hcomm
  have hXn := Derivation.congr_fun (lie_jetTotalDerivX_jetTotalDerivT Fn) Jm
  have hXm := Derivation.congr_fun (lie_jetTotalDerivX_jetTotalDerivT Fm) Jn
  rw [Derivation.commutator_apply, zero_apply, sub_eq_zero] at hXn hXm
  rw [map_sub, hXn, hXm, ← hJm, ← hJn, ← Derivation.commutator_apply, hlie,
    zero_apply]

/-- Over a coefficient ring `R` with `[NoZeroSMulDivisors ℕ R]` (i.e. torsion-free as a
`ℤ`-module), the kernel of the formal total spatial derivative `∂_x` on `MvPolynomial (κ × ℕ) R`
consists precisely of the constant polynomials `g = C (constantCoeff g)`. -/
theorem jetTotalDerivX_eq_zero_iff [NoZeroSMulDivisors ℕ R] (g : MvPolynomial (κ × ℕ) R) :
    jetTotalDerivX g = 0 ↔ g = C (constantCoeff g) := by
  classical
  refine ⟨fun hg ↦ ?_, fun hg ↦ by rw [hg]; exact Derivation.map_algebraMap _ _⟩
  rw [constantCoeff_eq, ← vars_eq_empty_iff_eq_C]
  by_contra hne
  replace hne : g.vars.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
  let pmax : ℕ := (g.vars.image Prod.snd).max' (hne.image Prod.snd)
  obtain ⟨⟨i0, p0⟩, hip0, hp0 : p0 = pmax⟩ :=
    Finset.mem_image.mp (Finset.max'_mem (g.vars.image Prod.snd) (hne.image Prod.snd))
  subst hp0
  have hle (ip : κ × ℕ) (hip : ip ∈ g.vars) : ip.2 ≤ pmax :=
    Finset.le_max' (g.vars.image Prod.snd) ip.2 (Finset.mem_image_of_mem Prod.snd hip)
  have hnotMem : (i0, pmax + 1) ∉ g.vars := fun hmem ↦
    Nat.not_succ_le_self pmax (hle (i0, pmax + 1) hmem)
  have hpd0 (ip : κ × ℕ) : pderiv (i0, pmax + 1) (pderiv ip g) = 0 := by
    rw [pderiv_comm, pderiv_eq_zero_of_notMem_vars hnotMem, map_zero]
  have hpd := congrArg (pderiv (i0, pmax + 1)) (jetTotalDerivX_eq_sum_pderiv g)
  rw [hg, map_zero, map_sum] at hpd
  have hsum :
      ∑ ip ∈ g.vars, pderiv (i0, pmax + 1) (pderiv ip g * X (ip.1, ip.2 + 1)) =
        pderiv (i0, pmax) g := by
    rw [Finset.sum_eq_single (i0, pmax)]
    · rw [Derivation.leibniz, pderiv_X_self, hpd0 (i0, pmax), smul_zero, smul_eq_mul, mul_one,
        add_zero]
    · intro ip hip hne_ip
      have hne_succ : (ip.1, ip.2 + 1) ≠ (i0, pmax + 1) := by
        intro heq
        apply hne_ip
        ext
        · exact (Prod.mk.inj heq).1
        · exact Nat.succ.inj (Prod.mk.inj heq).2
      rw [Derivation.leibniz, pderiv_X_of_ne hne_succ, hpd0 ip, smul_zero, smul_zero, add_zero]
    · intro habs
      exact (habs hip0).elim
  rw [hsum] at hpd
  obtain ⟨m, hm, hmi0⟩ := (mem_vars_iff_mem_support (i0, pmax)).mp hip0
  have hm_pos : m (i0, pmax) ≠ 0 := Finsupp.mem_support_iff.mp hmi0
  let m' : κ × ℕ →₀ ℕ := m - Finsupp.single (i0, pmax) 1
  have hsub : m' + Finsupp.single (i0, pmax) 1 = m := by
    ext v
    by_cases hv : v = (i0, pmax)
    · subst hv
      simp [m', Nat.sub_add_cancel (Nat.pos_of_ne_zero hm_pos)]
    · simp [m', Finsupp.single_eq_of_ne hv]
  have hval : m' (i0, pmax) + 1 = m (i0, pmax) := by
    simpa using congrArg (fun f : κ × ℕ →₀ ℕ ↦ f (i0, pmax)) hsub
  have hcoeff := coeff_pderiv (i := (i0, pmax)) g m'
  rw [← hpd, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, hsub, ← Nat.cast_one, ← Nat.cast_add,
    hval, mul_comm, ← nsmul_eq_mul] at hcoeff
  exact mem_support_iff.mp hm ((smul_eq_zero.mp hcoeff.symm).resolve_left hm_pos)

/-- Under `[NoZeroSMulDivisors ℕ R]`, if `(ρ, Jn)` and `(ρ, Jm)` are conservation laws for
commuting `(1+1)`-dimensional evolutionary flows `Fn` and `Fm` with the same conserved density `ρ`,
then `∂_{t_n} J_m - ∂_{t_m} J_n` is a constant polynomial. -/
theorem jetTotalDerivT_flux_sub_eq_C_constantCoeff [NoZeroSMulDivisors ℕ R]
    {Fn Fm : κ → MvPolynomial (κ × ℕ) R} {ρ : MvPolynomial κ R}
    {Jn Jm : MvPolynomial (κ × ℕ) R}
    (hcomm : AreCommutingJetFlows Fn Fm)
    (hJn : IsJetConservationLaw Fn ρ Jn)
    (hJm : IsJetConservationLaw Fm ρ Jm) :
    jetTotalDerivT Fn Jm - jetTotalDerivT Fm Jn =
      C (constantCoeff (jetTotalDerivT Fn Jm - jetTotalDerivT Fm Jn)) :=
  (jetTotalDerivX_eq_zero_iff _).mp (jetTotalDerivX_jetTotalDerivT_flux_sub_eq_zero hcomm hJn hJm)

/-- The formal total spatial derivative `∂_x f` of any differential polynomial has zero constant
term. -/
theorem constantCoeff_jetTotalDerivX (f : MvPolynomial (κ × ℕ) R) :
    constantCoeff (jetTotalDerivX f) = 0 := by
  rw [jetTotalDerivX_eq_sum_pderiv, map_sum]
  refine Finset.sum_eq_zero fun ip _ ↦ ?_
  rw [map_mul, constantCoeff_X, mul_zero]

/-- For every non-zero order `p ≠ 0`, the iterated total spatial derivative `(∂_x)^p f` has zero
constant term. -/
theorem constantCoeff_iterate_jetTotalDerivX {p : ℕ} (hp : p ≠ 0)
    (f : MvPolynomial (κ × ℕ) R) :
    constantCoeff ((jetTotalDerivX)^[p] f) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
  rw [Function.iterate_succ_apply', constantCoeff_jetTotalDerivX]

/-- If the evolutionary vector field `F` has no constant source term (`constantCoeff (F i) = 0`
for all `i : κ`, i.e., `u = 0` is an equilibrium of `u^i_t = F^i`), then `∂_t f` has zero constant
term for every differential polynomial `f`. -/
theorem constantCoeff_jetTotalDerivT_of_constantCoeff_eq_zero
    {F : κ → MvPolynomial (κ × ℕ) R} (hF : ∀ i, constantCoeff (F i) = 0)
    (f : MvPolynomial (κ × ℕ) R) :
    constantCoeff (jetTotalDerivT F f) = 0 := by
  rw [jetTotalDerivT_eq_sum_pderiv, map_sum]
  refine Finset.sum_eq_zero fun ⟨i, p⟩ _ ↦ ?_
  rw [map_mul]
  rcases eq_or_ne p 0 with rfl | hp
  · rw [Function.iterate_zero_apply, hF i, mul_zero]
  · rw [constantCoeff_iterate_jetTotalDerivX hp, mul_zero]

/-- **Flux involution for commuting `(1+1)`-dimensional flows**: under `[NoZeroSMulDivisors ℕ R]`,
if `Fn` and `Fm` are commuting evolutionary flows, `(ρ, Jn)` and `(ρ, Jm)` are conservation laws
for `Fn` and `Fm` with the same conserved density `ρ`, and `∂_{t_n} J_m` and `∂_{t_m} J_n` have
equal constant terms, then `∂_{t_n} J_m - ∂_{t_m} J_n = 0`. -/
theorem jetTotalDerivT_flux_sub_eq_zero [NoZeroSMulDivisors ℕ R]
    {Fn Fm : κ → MvPolynomial (κ × ℕ) R} {ρ : MvPolynomial κ R}
    {Jn Jm : MvPolynomial (κ × ℕ) R}
    (hcomm : AreCommutingJetFlows Fn Fm)
    (hJn : IsJetConservationLaw Fn ρ Jn)
    (hJm : IsJetConservationLaw Fm ρ Jm)
    (hconst : constantCoeff (jetTotalDerivT Fn Jm) = constantCoeff (jetTotalDerivT Fm Jn)) :
    jetTotalDerivT Fn Jm - jetTotalDerivT Fm Jn = 0 := by
  rw [jetTotalDerivT_flux_sub_eq_C_constantCoeff hcomm hJn hJm, map_sub, hconst, sub_self,
    map_zero]

/-- **Flux involution for commuting `(1+1)`-dimensional flows with zero constant term**: under
`[NoZeroSMulDivisors ℕ R]`, if `Fn` and `Fm` are commuting evolutionary flows satisfying the
vacuum condition `constantCoeff (Fn i) = 0` and `constantCoeff (Fm i) = 0`, and `(ρ, Jn)` and
`(ρ, Jm)` are conservation laws for `Fn` and `Fm` with the same conserved density `ρ`, then
`∂_{t_n} J_m - ∂_{t_m} J_n = 0`. -/
theorem jetTotalDerivT_flux_sub_eq_zero_of_constantCoeff_flow_eq_zero [NoZeroSMulDivisors ℕ R]
    {Fn Fm : κ → MvPolynomial (κ × ℕ) R} {ρ : MvPolynomial κ R}
    {Jn Jm : MvPolynomial (κ × ℕ) R}
    (hcomm : AreCommutingJetFlows Fn Fm)
    (hJn : IsJetConservationLaw Fn ρ Jn)
    (hJm : IsJetConservationLaw Fm ρ Jm)
    (hFn0 : ∀ i, constantCoeff (Fn i) = 0)
    (hFm0 : ∀ i, constantCoeff (Fm i) = 0) :
    jetTotalDerivT Fn Jm - jetTotalDerivT Fm Jn = 0 := by
  refine jetTotalDerivT_flux_sub_eq_zero hcomm hJn hJm ?_
  rw [constantCoeff_jetTotalDerivT_of_constantCoeff_eq_zero hFn0,
    constantCoeff_jetTotalDerivT_of_constantCoeff_eq_zero hFm0]

end JetFlowCommutativity

section DeformedFlowCommutativity

variable {R A κ ι : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- **Commutativity of the deformed `T̂`-flows on the deformed vector fields**: if `Fn` and `Fm` are
commuting `(1+1)`-dimensional evolutionary flows with conservation laws `(ρ α, Jn α)` and
`(ρ α, Jm α)` sharing the order-zero conserved densities `ρ α`, and `u : κ → A` satisfies both
deformed systems `T̂_n u^i = F̄^i_n` and `T̂_m u^i = F̄^i_m`, then
`T̂_n F̄^i_m - T̂_m F̄^i_n = 0` for every component `i : κ`. -/
theorem deformedTimeDeriv_flow_sub_eq_zero [Fintype ι]
    (dtn dtm dx : Derivation R A A) (daux : ι → Derivation R A A)
    (ρ : ι → MvPolynomial κ R) (Jn Jm : ι → MvPolynomial (κ × ℕ) R)
    (Fn Fm : κ → MvPolynomial (κ × ℕ) R) (u : κ → A)
    (hxtn : ⁅dx, dtn⁆ = 0)
    (hxtm : ⁅dx, dtm⁆ = 0)
    (hxaux : ∀ α, ⁅dx, daux α⁆ = 0)
    (htnaux : ∀ α, ⁅dtn, daux α⁆ = 0)
    (htmaux : ∀ α, ⁅dtm, daux α⁆ = 0)
    (haux : ∀ α β, ⁅daux α, daux β⁆ = 0)
    (hcomm : AreCommutingJetFlows Fn Fm)
    (hJn : ∀ α, IsJetConservationLaw Fn (ρ α) (Jn α))
    (hJm : ∀ α, IsJetConservationLaw Fm (ρ α) (Jm α))
    (hun : ∀ i, deformedTimeDeriv dtn dx daux ρ Jn u (u i) =
      deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (Fn i))
    (hum : ∀ i, deformedTimeDeriv dtm dx daux ρ Jm u (u i) =
      deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (Fm i))
    (i : κ) :
    deformedTimeDeriv dtn dx daux ρ Jn u
        (deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (Fm i)) -
      deformedTimeDeriv dtm dx daux ρ Jm u
        (deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (Fn i)) = 0 := by
  rw [deformedTimeDeriv_deformJetPoly_eq dtn dx daux ρ Jn Fn u hxtn hxaux htnaux haux hJn hun
      (Fm i),
    deformedTimeDeriv_deformJetPoly_eq dtm dx daux ρ Jm Fm u hxtm hxaux htmaux haux hJm hum
      (Fn i),
    (areCommutingJetFlows_iff Fn Fm).mp hcomm i, sub_self]

/-- **Involution of the deformed time operators `T̂_n` and `T̂_m` on the field components**: under
the hypotheses of `deformedTimeDeriv_flow_sub_eq_zero`, the commutator `[T̂_n, T̂_m]` vanishes on
every field component `u i`: `[T̂_n, T̂_m] u^i = 0`. -/
theorem lie_deformedTimeDeriv_apply_eq_zero [Fintype ι]
    (dtn dtm dx : Derivation R A A) (daux : ι → Derivation R A A)
    (ρ : ι → MvPolynomial κ R) (Jn Jm : ι → MvPolynomial (κ × ℕ) R)
    (Fn Fm : κ → MvPolynomial (κ × ℕ) R) (u : κ → A)
    (hxtn : ⁅dx, dtn⁆ = 0)
    (hxtm : ⁅dx, dtm⁆ = 0)
    (hxaux : ∀ α, ⁅dx, daux α⁆ = 0)
    (htnaux : ∀ α, ⁅dtn, daux α⁆ = 0)
    (htmaux : ∀ α, ⁅dtm, daux α⁆ = 0)
    (haux : ∀ α β, ⁅daux α, daux β⁆ = 0)
    (hcomm : AreCommutingJetFlows Fn Fm)
    (hJn : ∀ α, IsJetConservationLaw Fn (ρ α) (Jn α))
    (hJm : ∀ α, IsJetConservationLaw Fm (ρ α) (Jm α))
    (hun : ∀ i, deformedTimeDeriv dtn dx daux ρ Jn u (u i) =
      deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (Fn i))
    (hum : ∀ i, deformedTimeDeriv dtm dx daux ρ Jm u (u i) =
      deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (Fm i))
    (i : κ) :
    ⁅deformedTimeDeriv dtn dx daux ρ Jn u,
      deformedTimeDeriv dtm dx daux ρ Jm u⁆ (u i) = 0 := by
  rw [Derivation.commutator_apply, hum i, hun i]
  exact deformedTimeDeriv_flow_sub_eq_zero dtn dtm dx daux ρ Jn Jm Fn Fm u
    hxtn hxtm hxaux htnaux htmaux haux hcomm hJn hJm hun hum i

/-- Commutator expansion for two deformed time derivations `∂_{t_m} + ∑_α J_{mα} ∂_{x^α}` and
`∂_{t_n} + ∑_β J_{nβ} ∂_{x^β}` when `∂_{t_m}` and `∂_{t_n}` commute with the pairwise commuting
auxiliary spatial derivations `∂_{x^α}`:
`[∂_{t_m} + ∑_α J_{mα} ∂_{x^α}, ∂_{t_n} + ∑_β J_{nβ} ∂_{x^β}] a =
  [∂_{t_m}, ∂_{t_n}] a +
    ∑_α ((∂_{t_m} + ∑_β J_{mβ} ∂_{x^β})(J_{nα}) -
      (∂_{t_n} + ∑_β J_{nβ} ∂_{x^β})(J_{mα})) ∂_{x^α} a`. -/
theorem lie_add_sum_smul_timeDeriv_apply [Fintype ι] (dtm dtn : Derivation R A A)
    (daux : ι → Derivation R A A) (Jm Jn : ι → A)
    (hma : ∀ α, ⁅dtm, daux α⁆ = 0)
    (hna : ∀ α, ⁅dtn, daux α⁆ = 0)
    (haux : ∀ α β, ⁅daux α, daux β⁆ = 0) (a : A) :
    ⁅dtm + ∑ α, Jm α • daux α, dtn + ∑ β, Jn β • daux β⁆ a =
      ⁅dtm, dtn⁆ a +
        ∑ α : ι,
          ((dtm + ∑ β, Jm β • daux β) (Jn α) -
            (dtn + ∑ β, Jn β • daux β) (Jm α)) * daux α a := by
  have hma_eq (α : ι) (x : A) : dtm (daux α x) = daux α (dtm x) :=
    sub_eq_zero.mp (Derivation.congr_fun (hma α) x)
  have hna_eq (α : ι) (x : A) : dtn (daux α x) = daux α (dtn x) :=
    sub_eq_zero.mp (Derivation.congr_fun (hna α) x)
  have haux_eq (α β : ι) (x : A) : daux α (daux β x) = daux β (daux α x) :=
    sub_eq_zero.mp (Derivation.congr_fun (haux α β) x)
  simp only [Derivation.commutator_apply, add_apply, sum_apply, smul_apply, smul_eq_mul, map_add,
    map_sum, Derivation.leibniz, Finset.sum_mul, sub_mul, add_mul, mul_add, hma_eq, hna_eq,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hswap :
      ∑ β : ι, ∑ α : ι, Jm α * (Jn β * daux α (daux β a)) =
        ∑ β : ι, ∑ α : ι, Jn α * (Jm β * daux α (daux β a)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    rw [haux_eq α β a]
    ring
  have hmul1 (α : ι) : daux α a * dtm (Jn α) = dtm (Jn α) * daux α a := mul_comm _ _
  have hmul2 (α : ι) : daux α a * dtn (Jm α) = dtn (Jm α) * daux α a := mul_comm _ _
  have hmul3 (α β : ι) : Jm β * (daux α a * daux β (Jn α)) = Jm β * daux β (Jn α) * daux α a := by
    ring
  have hmul4 (α β : ι) : Jn β * (daux α a * daux β (Jm α)) = Jn β * daux β (Jm α) * daux α a := by
    ring
  rw [hswap]
  simp only [hmul1, hmul2, hmul3, hmul4]
  ring

/-- Expansion of the commutator `[T̂_m, T̂_n] a` of two deformed time derivations into the bare time
commutator `[∂_{t_m}, ∂_{t_n}] a` and the deformed flux commutator sum
`∑_α (T̂_m J̄_{nα} - T̂_n J̄_{mα}) ∂_{x^α} a`. -/
theorem lie_deformedTimeDeriv_eq_lie_timeDeriv_add_sum [Fintype ι]
    (dtm dtn dx : Derivation R A A) (daux : ι → Derivation R A A)
    (ρ : ι → MvPolynomial κ R) (Jm Jn : ι → MvPolynomial (κ × ℕ) R) (u : κ → A)
    (hma : ∀ α, ⁅dtm, daux α⁆ = 0)
    (hna : ∀ α, ⁅dtn, daux α⁆ = 0)
    (haux : ∀ α β, ⁅daux α, daux β⁆ = 0) (a : A) :
    ⁅deformedTimeDeriv dtm dx daux ρ Jm u,
      deformedTimeDeriv dtn dx daux ρ Jn u⁆ a =
      ⁅dtm, dtn⁆ a +
        ∑ α : ι,
          (deformedTimeDeriv dtm dx daux ρ Jm u
              (deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (Jn α)) -
            deformedTimeDeriv dtn dx daux ρ Jn u
              (deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (Jm α))) *
            daux α a := by
  simpa only [deformedTimeDeriv_def] using
    lie_add_sum_smul_timeDeriv_apply dtm dtn daux
      (fun α ↦ deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (Jm α))
      (fun α ↦ deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (Jn α))
      hma hna haux a

/-- **Deformed flux involution (general equal-constant-term form)**: under
`[NoZeroSMulDivisors ℕ R]`, if `Fn` and `Fm` are commuting `(1+1)`-dimensional flows,
`(ρ α, Jn α)` and `(ρ α, Jm α)` are conservation laws for `Fn` and `Fm` sharing the order-zero
conserved densities `ρ α`, `∂_{t_m} J_{nα}` and `∂_{t_n} J_{mα}` have equal constant terms, and
`u : κ → A` solves both deformed flows, then `T̂_m J̄_{nα} - T̂_n J̄_{mα} = 0` for every
`α : ι`. -/
theorem deformedTimeDeriv_flux_sub_eq_zero_of_constantCoeff
    [Fintype ι] [NoZeroSMulDivisors ℕ R]
    (dtm dtn dx : Derivation R A A) (daux : ι → Derivation R A A)
    (ρ : ι → MvPolynomial κ R) (Jm Jn : ι → MvPolynomial (κ × ℕ) R)
    (Fm Fn : κ → MvPolynomial (κ × ℕ) R) (u : κ → A)
    (hxtm : ⁅dx, dtm⁆ = 0)
    (hxtn : ⁅dx, dtn⁆ = 0)
    (hxaux : ∀ α, ⁅dx, daux α⁆ = 0)
    (htmaux : ∀ α, ⁅dtm, daux α⁆ = 0)
    (htnaux : ∀ α, ⁅dtn, daux α⁆ = 0)
    (haux : ∀ α β, ⁅daux α, daux β⁆ = 0)
    (hcomm : AreCommutingJetFlows Fn Fm)
    (hJm : ∀ α, IsJetConservationLaw Fm (ρ α) (Jm α))
    (hJn : ∀ α, IsJetConservationLaw Fn (ρ α) (Jn α))
    (hconst : ∀ α, constantCoeff (jetTotalDerivT Fn (Jm α)) =
      constantCoeff (jetTotalDerivT Fm (Jn α)))
    (hum : ∀ i, deformedTimeDeriv dtm dx daux ρ Jm u (u i) =
      deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (Fm i))
    (hun : ∀ i, deformedTimeDeriv dtn dx daux ρ Jn u (u i) =
      deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (Fn i))
    (α : ι) :
    deformedTimeDeriv dtm dx daux ρ Jm u
        (deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (Jn α)) -
      deformedTimeDeriv dtn dx daux ρ Jn u
        (deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (Jm α)) = 0 := by
  rw [deformedTimeDeriv_deformJetPoly_eq dtm dx daux ρ Jm Fm u hxtm hxaux htmaux haux hJm hum
      (Jn α),
    deformedTimeDeriv_deformJetPoly_eq dtn dx daux ρ Jn Fn u hxtn hxaux htnaux haux hJn hun
      (Jm α),
    ← map_sub,
    jetTotalDerivT_flux_sub_eq_zero (areCommutingJetFlows_symm hcomm) (hJm α) (hJn α)
      (hconst α).symm,
    map_zero]

/-- **Deformed flux involution**: under `[NoZeroSMulDivisors ℕ R]`, if `Fn` and `Fm` are commuting
`(1+1)`-dimensional flows with zero constant terms (`constantCoeff (Fn i) = 0` and
`constantCoeff (Fm i) = 0`), `(ρ α, Jn α)` and `(ρ α, Jm α)` are conservation laws for `Fn` and
`Fm` sharing the order-zero conserved densities `ρ α`, and `u : κ → A` solves both deformed flows,
then `T̂_m J̄_{nα} - T̂_n J̄_{mα} = 0` for every `α : ι`. -/
theorem deformedTimeDeriv_flux_sub_eq_zero [Fintype ι] [NoZeroSMulDivisors ℕ R]
    (dtm dtn dx : Derivation R A A) (daux : ι → Derivation R A A)
    (ρ : ι → MvPolynomial κ R) (Jm Jn : ι → MvPolynomial (κ × ℕ) R)
    (Fm Fn : κ → MvPolynomial (κ × ℕ) R) (u : κ → A)
    (hxtm : ⁅dx, dtm⁆ = 0)
    (hxtn : ⁅dx, dtn⁆ = 0)
    (hxaux : ∀ α, ⁅dx, daux α⁆ = 0)
    (htmaux : ∀ α, ⁅dtm, daux α⁆ = 0)
    (htnaux : ∀ α, ⁅dtn, daux α⁆ = 0)
    (haux : ∀ α β, ⁅daux α, daux β⁆ = 0)
    (hcomm : AreCommutingJetFlows Fn Fm)
    (hJm : ∀ α, IsJetConservationLaw Fm (ρ α) (Jm α))
    (hJn : ∀ α, IsJetConservationLaw Fn (ρ α) (Jn α))
    (hFm0 : ∀ i, constantCoeff (Fm i) = 0)
    (hFn0 : ∀ i, constantCoeff (Fn i) = 0)
    (hum : ∀ i, deformedTimeDeriv dtm dx daux ρ Jm u (u i) =
      deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (Fm i))
    (hun : ∀ i, deformedTimeDeriv dtn dx daux ρ Jn u (u i) =
      deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (Fn i))
    (α : ι) :
    deformedTimeDeriv dtm dx daux ρ Jm u
        (deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (Jn α)) -
      deformedTimeDeriv dtn dx daux ρ Jn u
        (deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (Jm α)) = 0 :=
  deformedTimeDeriv_flux_sub_eq_zero_of_constantCoeff dtm dtn dx daux ρ Jm Jn Fm Fn u
    hxtm hxtn hxaux htmaux htnaux haux hcomm hJm hJn
    (fun α ↦ by
      rw [constantCoeff_jetTotalDerivT_of_constantCoeff_eq_zero hFn0,
        constantCoeff_jetTotalDerivT_of_constantCoeff_eq_zero hFm0])
    hum hun α

/-- **Commutativity of the deformed evolutionary time flows from `[T̂_m, T̂_n] u^i = 0` (general
equal-constant-term form)**: under `[NoZeroSMulDivisors ℕ R]`, if the deformed operators `T̂_m`
and `T̂_n` are in involution on `u i` (`[T̂_m, T̂_n] (u i) = 0`) and
`constantCoeff (∂_{t_n} J_{mα}) = constantCoeff (∂_{t_m} J_{nα})`, then the evolutionary time
derivatives commute on `u i`: `[∂_{t_m}, ∂_{t_n}] (u i) = 0`. -/
theorem lie_timeDeriv_apply_eq_zero_of_lie_deformedTimeDeriv_eq_zero_of_constantCoeff
    [Fintype ι] [NoZeroSMulDivisors ℕ R]
    (dtm dtn dx : Derivation R A A) (daux : ι → Derivation R A A)
    (ρ : ι → MvPolynomial κ R) (Jm Jn : ι → MvPolynomial (κ × ℕ) R)
    (Fm Fn : κ → MvPolynomial (κ × ℕ) R) (u : κ → A)
    (hxtm : ⁅dx, dtm⁆ = 0)
    (hxtn : ⁅dx, dtn⁆ = 0)
    (hxaux : ∀ α, ⁅dx, daux α⁆ = 0)
    (htmaux : ∀ α, ⁅dtm, daux α⁆ = 0)
    (htnaux : ∀ α, ⁅dtn, daux α⁆ = 0)
    (haux : ∀ α β, ⁅daux α, daux β⁆ = 0)
    (hcomm : AreCommutingJetFlows Fn Fm)
    (hJm : ∀ α, IsJetConservationLaw Fm (ρ α) (Jm α))
    (hJn : ∀ α, IsJetConservationLaw Fn (ρ α) (Jn α))
    (hconst : ∀ α, constantCoeff (jetTotalDerivT Fn (Jm α)) =
      constantCoeff (jetTotalDerivT Fm (Jn α)))
    (hum : ∀ i, deformedTimeDeriv dtm dx daux ρ Jm u (u i) =
      deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (Fm i))
    (hun : ∀ i, deformedTimeDeriv dtn dx daux ρ Jn u (u i) =
      deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (Fn i))
    (i : κ)
    (hT : ⁅deformedTimeDeriv dtm dx daux ρ Jm u,
      deformedTimeDeriv dtn dx daux ρ Jn u⁆ (u i) = 0) :
    ⁅dtm, dtn⁆ (u i) = 0 := by
  have hexp :=
    lie_deformedTimeDeriv_eq_lie_timeDeriv_add_sum dtm dtn dx daux ρ Jm Jn u
      htmaux htnaux haux (u i)
  have hsum :
      ∑ α : ι,
        (deformedTimeDeriv dtm dx daux ρ Jm u
            (deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (Jn α)) -
          deformedTimeDeriv dtn dx daux ρ Jn u
            (deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (Jm α))) *
          daux α (u i) = 0 := by
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [deformedTimeDeriv_flux_sub_eq_zero_of_constantCoeff dtm dtn dx daux ρ Jm Jn Fm Fn u
      hxtm hxtn hxaux htmaux htnaux haux hcomm hJm hJn hconst hum hun α, zero_mul]
  rw [hT, hsum, add_zero] at hexp
  exact hexp.symm

/-- **Commutativity of the deformed evolutionary time flows from `[T̂_m, T̂_n] u^i = 0`**: under
`[NoZeroSMulDivisors ℕ R]`, if the deformed operators `T̂_m` and `T̂_n` are in involution on `u i`
(`[T̂_m, T̂_n] (u i) = 0`), then the evolutionary time derivatives commute on `u i`:
`[∂_{t_m}, ∂_{t_n}] (u i) = 0`. -/
theorem lie_timeDeriv_apply_eq_zero_of_lie_deformedTimeDeriv_eq_zero
    [Fintype ι] [NoZeroSMulDivisors ℕ R]
    (dtm dtn dx : Derivation R A A) (daux : ι → Derivation R A A)
    (ρ : ι → MvPolynomial κ R) (Jm Jn : ι → MvPolynomial (κ × ℕ) R)
    (Fm Fn : κ → MvPolynomial (κ × ℕ) R) (u : κ → A)
    (hxtm : ⁅dx, dtm⁆ = 0)
    (hxtn : ⁅dx, dtn⁆ = 0)
    (hxaux : ∀ α, ⁅dx, daux α⁆ = 0)
    (htmaux : ∀ α, ⁅dtm, daux α⁆ = 0)
    (htnaux : ∀ α, ⁅dtn, daux α⁆ = 0)
    (haux : ∀ α β, ⁅daux α, daux β⁆ = 0)
    (hcomm : AreCommutingJetFlows Fn Fm)
    (hJm : ∀ α, IsJetConservationLaw Fm (ρ α) (Jm α))
    (hJn : ∀ α, IsJetConservationLaw Fn (ρ α) (Jn α))
    (hFm0 : ∀ i, constantCoeff (Fm i) = 0)
    (hFn0 : ∀ i, constantCoeff (Fn i) = 0)
    (hum : ∀ i, deformedTimeDeriv dtm dx daux ρ Jm u (u i) =
      deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (Fm i))
    (hun : ∀ i, deformedTimeDeriv dtn dx daux ρ Jn u (u i) =
      deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (Fn i))
    (i : κ)
    (hT : ⁅deformedTimeDeriv dtm dx daux ρ Jm u,
      deformedTimeDeriv dtn dx daux ρ Jn u⁆ (u i) = 0) :
    ⁅dtm, dtn⁆ (u i) = 0 :=
  lie_timeDeriv_apply_eq_zero_of_lie_deformedTimeDeriv_eq_zero_of_constantCoeff
    dtm dtn dx daux ρ Jm Jn Fm Fn u hxtm hxtn hxaux htmaux htnaux haux hcomm hJm hJn
    (fun α ↦ by
      rw [constantCoeff_jetTotalDerivT_of_constantCoeff_eq_zero hFn0,
        constantCoeff_jetTotalDerivT_of_constantCoeff_eq_zero hFm0])
    hum hun i hT

/-- **Commutativity of the deformed `(D+1)`-dimensional evolutionary hierarchy (general
equal-constant-term form)**: under `[NoZeroSMulDivisors ℕ R]`, if `Fn` and `Fm` are commuting
`(1+1)`-dimensional evolutionary flows, `(ρ α, Jn α)` and `(ρ α, Jm α)` are conservation laws
sharing `ρ α`, `constantCoeff (∂_{t_n} J_{mα}) = constantCoeff (∂_{t_m} J_{nα})`, and `u : κ → A`
solves both deformed systems `T̂_m u^i = F̄^i_m` and `T̂_n u^i = F̄^i_n`, then the evolutionary time
derivations commute on every field component: `[∂_{t_m}, ∂_{t_n}] (u i) = 0`. -/
theorem lie_timeDeriv_apply_eq_zero_of_constantCoeff [Fintype ι] [NoZeroSMulDivisors ℕ R]
    (dtm dtn dx : Derivation R A A) (daux : ι → Derivation R A A)
    (ρ : ι → MvPolynomial κ R) (Jm Jn : ι → MvPolynomial (κ × ℕ) R)
    (Fm Fn : κ → MvPolynomial (κ × ℕ) R) (u : κ → A)
    (hxtm : ⁅dx, dtm⁆ = 0)
    (hxtn : ⁅dx, dtn⁆ = 0)
    (hxaux : ∀ α, ⁅dx, daux α⁆ = 0)
    (htmaux : ∀ α, ⁅dtm, daux α⁆ = 0)
    (htnaux : ∀ α, ⁅dtn, daux α⁆ = 0)
    (haux : ∀ α β, ⁅daux α, daux β⁆ = 0)
    (hcomm : AreCommutingJetFlows Fn Fm)
    (hJm : ∀ α, IsJetConservationLaw Fm (ρ α) (Jm α))
    (hJn : ∀ α, IsJetConservationLaw Fn (ρ α) (Jn α))
    (hconst : ∀ α, constantCoeff (jetTotalDerivT Fn (Jm α)) =
      constantCoeff (jetTotalDerivT Fm (Jn α)))
    (hum : ∀ i, deformedTimeDeriv dtm dx daux ρ Jm u (u i) =
      deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (Fm i))
    (hun : ∀ i, deformedTimeDeriv dtn dx daux ρ Jn u (u i) =
      deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (Fn i))
    (i : κ) :
    ⁅dtm, dtn⁆ (u i) = 0 :=
  lie_timeDeriv_apply_eq_zero_of_lie_deformedTimeDeriv_eq_zero_of_constantCoeff
    dtm dtn dx daux ρ Jm Jn Fm Fn u hxtm hxtn hxaux htmaux htnaux haux hcomm hJm hJn hconst
    hum hun i
    (lie_deformedTimeDeriv_apply_eq_zero dtm dtn dx daux ρ Jm Jn Fm Fn u
      hxtm hxtn hxaux htmaux htnaux haux (areCommutingJetFlows_symm hcomm)
      hJm hJn hum hun i)

/-- **Commutativity of the deformed `(D+1)`-dimensional evolutionary hierarchy**: under
`[NoZeroSMulDivisors ℕ R]`, if `Fn` and `Fm` are commuting `(1+1)`-dimensional evolutionary flows
with zero constant terms, `(ρ α, Jn α)` and `(ρ α, Jm α)` are conservation laws for `Fn` and `Fm`
sharing the order-zero conserved densities `ρ α`, and `u : κ → A` satisfies both deformed systems
`T̂_m u^i = F̄^i_m` and `T̂_n u^i = F̄^i_n`, then the evolutionary time derivations commute on every
field component: `[∂_{t_m}, ∂_{t_n}] (u i) = 0`. -/
theorem lie_timeDeriv_apply_eq_zero [Fintype ι] [NoZeroSMulDivisors ℕ R]
    (dtm dtn dx : Derivation R A A) (daux : ι → Derivation R A A)
    (ρ : ι → MvPolynomial κ R) (Jm Jn : ι → MvPolynomial (κ × ℕ) R)
    (Fm Fn : κ → MvPolynomial (κ × ℕ) R) (u : κ → A)
    (hxtm : ⁅dx, dtm⁆ = 0)
    (hxtn : ⁅dx, dtn⁆ = 0)
    (hxaux : ∀ α, ⁅dx, daux α⁆ = 0)
    (htmaux : ∀ α, ⁅dtm, daux α⁆ = 0)
    (htnaux : ∀ α, ⁅dtn, daux α⁆ = 0)
    (haux : ∀ α β, ⁅daux α, daux β⁆ = 0)
    (hcomm : AreCommutingJetFlows Fn Fm)
    (hJm : ∀ α, IsJetConservationLaw Fm (ρ α) (Jm α))
    (hJn : ∀ α, IsJetConservationLaw Fn (ρ α) (Jn α))
    (hFm0 : ∀ i, constantCoeff (Fm i) = 0)
    (hFn0 : ∀ i, constantCoeff (Fn i) = 0)
    (hum : ∀ i, deformedTimeDeriv dtm dx daux ρ Jm u (u i) =
      deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (Fm i))
    (hun : ∀ i, deformedTimeDeriv dtn dx daux ρ Jn u (u i) =
      deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (Fn i))
    (i : κ) :
    ⁅dtm, dtn⁆ (u i) = 0 :=
  lie_timeDeriv_apply_eq_zero_of_constantCoeff
    dtm dtn dx daux ρ Jm Jn Fm Fn u hxtm hxtn hxaux htmaux htnaux haux hcomm hJm hJn
    (fun α ↦ by
      rw [constantCoeff_jetTotalDerivT_of_constantCoeff_eq_zero hFn0,
        constantCoeff_jetTotalDerivT_of_constantCoeff_eq_zero hFm0])
    hum hun i

/-- **Joint non-vacuity witness for Proposition 5, Lemma 6, and Proposition 7**: on
`A = MvPolynomial (Fin 4) ℚ` with coordinates `(t_1, t_3, x, y)`, the commuting flows
`u_{t_1} = u_x` and `u_{t_3} = u_{xxx} + u_x` share the conserved density `ρ(u) = u` with fluxes
`J_1 = u` and `J_3 = u_{xx} + u`, and the genuinely `(2+1)`-dimensional field
`u(t_1, t_3, x, y) = t_1 + t_3 + x + y` (`∂_{t_1} u ≠ 0`, `∂_{t_3} u ≠ 0`, `∂_x u ≠ 0`,
`∂_y u ≠ 0`) solves both deformed systems `T̂_1 u = F̄_1` and `T̂_3 u = F̄_3`, giving
`[∂_{t_1}, ∂_{t_3}] u = 0`. -/
theorem exists_commuting_deformed_flows_witness :
    ∃ (dt1 dt3 dx : Derivation ℚ (MvPolynomial (Fin 4) ℚ) (MvPolynomial (Fin 4) ℚ))
      (daux : Unit → Derivation ℚ (MvPolynomial (Fin 4) ℚ) (MvPolynomial (Fin 4) ℚ))
      (ρ : Unit → MvPolynomial Unit ℚ)
      (J1 J3 F1 F3 : Unit → MvPolynomial (Unit × ℕ) ℚ)
      (u : Unit → MvPolynomial (Fin 4) ℚ),
      ⁅dx, dt1⁆ = 0 ∧ ⁅dx, dt3⁆ = 0 ∧
      (∀ α, ⁅dx, daux α⁆ = 0) ∧ (∀ α, ⁅dt1, daux α⁆ = 0) ∧ (∀ α, ⁅dt3, daux α⁆ = 0) ∧
      (∀ α β, ⁅daux α, daux β⁆ = 0) ∧
      AreCommutingJetFlows F3 F1 ∧
      (∀ α, IsJetConservationLaw F1 (ρ α) (J1 α)) ∧
      (∀ α, IsJetConservationLaw F3 (ρ α) (J3 α)) ∧
      (∀ i, constantCoeff (F1 i) = 0) ∧ (∀ i, constantCoeff (F3 i) = 0) ∧
      (∀ i, dt1 (u i) ≠ 0 ∧ dt3 (u i) ≠ 0 ∧ dx (u i) ≠ 0 ∧ ∀ α, daux α (u i) ≠ 0) ∧
      (∀ i, deformedTimeDeriv dt1 dx daux ρ J1 u (u i) =
        deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (F1 i)) ∧
      (∀ i, deformedTimeDeriv dt3 dx daux ρ J3 u (u i) =
        deformJetPoly (deformedSpatialDeriv dx daux ρ u) u (F3 i)) ∧
      ∀ i, ⁅dt1, dt3⁆ (u i) = 0 := by
  have hpcomm (a b : Fin 4) :
      ⁅(pderiv (R := ℚ) a :
          Derivation ℚ (MvPolynomial (Fin 4) ℚ) (MvPolynomial (Fin 4) ℚ)),
        pderiv (R := ℚ) b⁆ = 0 := by
    apply Derivation.ext
    intro p
    rw [Derivation.commutator_apply, pderiv_comm (R := ℚ) a b p, sub_self]
    rfl
  let dt1 : Derivation ℚ (MvPolynomial (Fin 4) ℚ) (MvPolynomial (Fin 4) ℚ) := pderiv 0
  let dt3 : Derivation ℚ (MvPolynomial (Fin 4) ℚ) (MvPolynomial (Fin 4) ℚ) := pderiv 1
  let dx : Derivation ℚ (MvPolynomial (Fin 4) ℚ) (MvPolynomial (Fin 4) ℚ) := pderiv 2
  let dy : Derivation ℚ (MvPolynomial (Fin 4) ℚ) (MvPolynomial (Fin 4) ℚ) := pderiv 3
  let ρ : Unit → MvPolynomial Unit ℚ := fun _ ↦ X ()
  let J1 : Unit → MvPolynomial (Unit × ℕ) ℚ := fun _ ↦ X ((), 0)
  let J3 : Unit → MvPolynomial (Unit × ℕ) ℚ := fun _ ↦ X ((), 2) + X ((), 0)
  let F1 : Unit → MvPolynomial (Unit × ℕ) ℚ := fun _ ↦ X ((), 1)
  let F3 : Unit → MvPolynomial (Unit × ℕ) ℚ := fun _ ↦ X ((), 3) + X ((), 1)
  let u₀ : MvPolynomial (Fin 4) ℚ := X 0 + X 1 + X 2 + X 3
  let u : Unit → MvPolynomial (Fin 4) ℚ := fun _ ↦ u₀
  have hcomm : AreCommutingJetFlows F3 F1 := fun i ↦ by
    cases i
    simp [F1, F3, Function.iterate_succ_apply']
  have hJ1 : ∀ α, IsJetConservationLaw F1 (ρ α) (J1 α) := fun _ ↦ by
    simp [isJetConservationLaw_iff, ρ, J1, F1]
  have hJ3 : ∀ α, IsJetConservationLaw F3 (ρ α) (J3 α) := fun _ ↦ by
    simp [isJetConservationLaw_iff, ρ, J3, F3]
  have hF10 : ∀ i, constantCoeff (F1 i) = 0 := fun _ ↦ by simp [F1]
  have hF30 : ∀ i, constantCoeff (F3 i) = 0 := fun _ ↦ by simp [F3]
  have hdt1 : dt1 u₀ = 1 := by
    simp [dt1, u₀, pderiv_X_of_ne (by decide : (1 : Fin 4) ≠ 0),
      pderiv_X_of_ne (by decide : (2 : Fin 4) ≠ 0),
      pderiv_X_of_ne (by decide : (3 : Fin 4) ≠ 0)]
  have hdt3 : dt3 u₀ = 1 := by
    simp [dt3, u₀, pderiv_X_of_ne (by decide : (0 : Fin 4) ≠ 1),
      pderiv_X_of_ne (by decide : (2 : Fin 4) ≠ 1),
      pderiv_X_of_ne (by decide : (3 : Fin 4) ≠ 1)]
  have hdx : dx u₀ = 1 := by
    simp [dx, u₀, pderiv_X_of_ne (by decide : (0 : Fin 4) ≠ 2),
      pderiv_X_of_ne (by decide : (1 : Fin 4) ≠ 2),
      pderiv_X_of_ne (by decide : (3 : Fin 4) ≠ 2)]
  have hdy : dy u₀ = 1 := by
    simp [dy, u₀, pderiv_X_of_ne (by decide : (0 : Fin 4) ≠ 3),
      pderiv_X_of_ne (by decide : (1 : Fin 4) ≠ 3),
      pderiv_X_of_ne (by decide : (2 : Fin 4) ≠ 3)]
  have hLu : deformedSpatialDeriv dx (fun _ ↦ dy) ρ u u₀ = 1 + u₀ := by
    simp [deformedSpatialDeriv_apply, ρ, u, hdx, hdy, mul_one]
  have hL1u : deformedSpatialDeriv dx (fun _ ↦ dy) ρ u (1 + u₀) = 1 + u₀ := by
    rw [map_add, Derivation.map_one_eq_zero, zero_add, hLu]
  have hL2 : (deformedSpatialDeriv dx (fun _ ↦ dy) ρ u)^[2] u₀ = 1 + u₀ := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hLu, hL1u]
  have hL3 : (deformedSpatialDeriv dx (fun _ ↦ dy) ρ u)^[3] u₀ = 1 + u₀ := by
    rw [Function.iterate_succ_apply', hL2, hL1u]
  have hu1 :
      ∀ i, deformedTimeDeriv dt1 dx (fun _ ↦ dy) ρ J1 u (u i) =
        deformJetPoly (deformedSpatialDeriv dx (fun _ ↦ dy) ρ u) u (F1 i) := fun i ↦ by
    cases i
    simp only [deformedTimeDeriv_apply, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, deformJetPoly_X, Function.iterate_zero_apply, Function.iterate_one,
      F1, J1, u]
    rw [hdt1, hdy, hLu, mul_one]
  have hu3 :
      ∀ i, deformedTimeDeriv dt3 dx (fun _ ↦ dy) ρ J3 u (u i) =
        deformJetPoly (deformedSpatialDeriv dx (fun _ ↦ dy) ρ u) u (F3 i) := fun i ↦ by
    cases i
    simp only [deformedTimeDeriv_apply, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, map_add, deformJetPoly_X, Function.iterate_zero_apply,
      Function.iterate_one, F3, J3, u]
    rw [hdt3, hdy, hL2, hL3, hLu, mul_one]
    ring
  refine ⟨dt1, dt3, dx, fun _ ↦ dy, ρ, J1, J3, F1, F3, u,
    hpcomm 2 0, hpcomm 2 1, fun _ ↦ hpcomm 2 3, fun _ ↦ hpcomm 0 3, fun _ ↦ hpcomm 1 3,
    fun _ _ ↦ hpcomm 3 3, hcomm, hJ1, hJ3, hF10, hF30, ?_, hu1, hu3, fun i ↦
      lie_timeDeriv_apply_eq_zero dt1 dt3 dx (fun _ ↦ dy) ρ J1 J3 F1 F3 u
        (hpcomm 2 0) (hpcomm 2 1) (fun _ ↦ hpcomm 2 3) (fun _ ↦ hpcomm 0 3) (fun _ ↦ hpcomm 1 3)
        (fun _ _ ↦ hpcomm 3 3) hcomm hJ1 hJ3 hF10 hF30 hu1 hu3 i⟩
  intro i
  cases i
  refine ⟨?_, ?_, ?_, fun _ ↦ ?_⟩
  · simp [u, hdt1]
  · simp [u, hdt3]
  · simp [u, hdx]
  · simp [u, hdy]

end DeformedFlowCommutativity

end Papers.arxiv_2305_08449
