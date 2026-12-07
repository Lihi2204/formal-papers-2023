module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mads J. Damgaard, "Self-adjointness of a
   simplified Dirac interaction operator without any cutoffs", arXiv:2311.12870 (v4),
   https://arxiv.org/abs/2311.12870. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Fock Hilbert Space, Dirac Interaction Operators, and Support Geometry

This module formalizes the Fock-like Hilbert space $\mathbf{H} = \bigoplus_{n=0}^\infty
L^2(\mathbb{R}^{3n+3}, \mathbb{C})$ for a single fermion interacting with a variable number of
photons in momentum space, the pointwise creation and annihilation interaction operators
$\hat A^+_{n-1}$, $\hat A^-_n$, and $\hat A$, the recursive momentum shell support sets $p_n$,
$E_n$, and $F_n$, the key disjointness theorem
$F_{n-1} \times \mathbb{R}^3 \subseteq F_n^\complement$, the projection operators $\hat 1_T$ and
$\hat 1_{T^\complement}$, and the domain subsets $V$, $U$, and
$\mathrm{Dom}(\hat H_\mathrm{I}) = V \cap U$ from Sections 2, 3, and 4 of Mads J. Damgaard,
*Self-adjointness of a simplified Dirac interaction operator without any cutoffs*
(`arXiv:2311.12870v4`).

## Main declarations

* `Papers.«arxiv-2311.12870».PhotonMomenta`: the $n$-photon momentum space
  $(\mathbb{R}^3)^n = \mathrm{Fin}\, n \to \mathbb{R}^3$.
* `Papers.«arxiv-2311.12870».ConfigSpace`: the $n$-photon plus single-fermion momentum
  configuration space $(\mathbb{R}^3)^n \times \mathbb{R}^3 \cong \mathbb{R}^{3n+3}$.
* `Papers.«arxiv-2311.12870».SectorHilbert`: the $n$-photon sector Hilbert space
  $L^2(\mathbb{R}^{3n+3}, \mathbb{C})$.
* `Papers.«arxiv-2311.12870».FockHilbert`: the total Hilbert space
  $\mathbf{H} = \ell^2(\mathbb{N}, n \mapsto L^2(\mathbb{R}^{3n+3}, \mathbb{C}))$.
* `Papers.«arxiv-2311.12870».ketSector`: canonical single-sector embedding
  $\ket{\psi_n} \in \mathbf{H}$.
* `Papers.«arxiv-2311.12870».removeCoord`, `Papers.«arxiv-2311.12870».insertCoord`,
  `Papers.«arxiv-2311.12870».permCoord`: photon coordinate deletion, insertion, and permutation
  operations together with their volume-preservation properties.
* `Papers.«arxiv-2311.12870».aPlusTerm`, `Papers.«arxiv-2311.12870».aPlusSector`,
  `Papers.«arxiv-2311.12870».aMinusTerm`, `Papers.«arxiv-2311.12870».aMinusSector`,
  `Papers.«arxiv-2311.12870».aOpSector`: the pointwise photon creation and annihilation operators
  $\hat A^+_{n-1,l}$, $\hat A^+_{n-1}$, $\hat A^-_{n,l}$, $\hat A^-_n$, and $\hat A$, with
  $\mathrm{AEStronglyMeasurable}$ preservation and a.e.-congruence theorems.
* `Papers.«arxiv-2311.12870».pWeight`, `Papers.«arxiv-2311.12870».pWeightNat`,
  `Papers.«arxiv-2311.12870».shellE`, `Papers.«arxiv-2311.12870».symmetrizeSet`,
  `Papers.«arxiv-2311.12870».extendPhotonSet`, `Papers.«arxiv-2311.12870».setF`: the growth
  weights $p_n$, shell sets $E_n$, permutation symmetrizer $\mathcal{S}$, and recursive support sets
  $F_n$.
* `Papers.«arxiv-2311.12870».extendPhotonSet_setF_subset_compl`,
  `Papers.«arxiv-2311.12870».symmetrizeSet_extendPhotonSet_setF_subset_compl`,
  `Papers.«arxiv-2311.12870».indicator_setF_aPlusSector_indicator_setF_eq_zero`,
  `Papers.«arxiv-2311.12870».indicator_setF_aPlusSector_indicator_compl_eq`: the key disjointness
  theorem $F_{n-1} \times \mathbb{R}^3 \subseteq F_n^\complement$ and its support-vanishing
  consequences for $\hat A^+_n$.
* `Papers.«arxiv-2311.12870».projT`, `Papers.«arxiv-2311.12870».projTCompl`,
  `Papers.«arxiv-2311.12870».inDomainV`, `Papers.«arxiv-2311.12870».inDomainU`,
  `Papers.«arxiv-2311.12870».inDomainH`: the orthogonal indicator projections $\hat 1_T$ and
  $\hat 1_{T^\complement}$ and the domain predicates $V$, $U$, and
  $\mathrm{Dom}(\hat H_\mathrm{I}) = V \cap U$.

## Source correspondence

* Section 2, Eq. `\label{inner_product}` -> `fock_inner_eq_tsum`, `sector_inner_eq_integral`
* Section 2, Eq. `\label{norm}` -> `fock_norm_sq_eq_tsum`
* Section 2, Eq. `\label{hat_A}` -> `aOpSector`
* Section 2, Eq. `\label{A_plus_n_minus_1}` -> `aPlusSector`
* Section 2, Eq. `\label{A_minus_n}` -> `aMinusSector`
* Section 5, Eq. `\label{hat_A_n_l}` -> `aMinusTerm`
* Section 7, Eq. `\label{A_plus_n_l_minus_1}` -> `aPlusTerm`
* Section 3, Eq. `\label{p_n}` -> `pWeight`, `pWeightNat`
* Section 3, Eq. `\label{E_n}` -> `shellE`
* Section 3, Eq. `\label{F_n}` -> `setF`
* Section 3, Eq. `\label{hat_1_Ts}` -> `indicatorT`, `indicatorTCompl`, `projT`, `projTCompl`
* Section 3, Eq. `\label{V_def}` -> `vSectorFn`, `inDomainV`, `inDomainU`, `inDomainH`
* Section 4, Eq. `\label{F_n_minus_1_productions_are_in_F_n_complement}` and Section 7, Eqs.
  `\label{F_n_minus_1_productions_are_in_F_n_complement_v2}`,
  `\label{F_n_minus_1_productions_are_in_F_n_complement_v3}`,
  `\label{F_n_minus_1_productions_are_in_F_n_complement_v4}` ->
  `extendPhotonSet_setF_subset_compl`, `symmetrizeSet_extendPhotonSet_setF_subset_compl`,
  `indicator_setF_aPlusSector_indicator_setF_eq_zero`,
  `indicator_setF_aPlusSector_indicator_compl_eq`
-/

public section

noncomputable section

open MeasureTheory Measure Filter Set Function
open scoped ENNReal NNReal Topology InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2311_12870

/-! ### 1. Carriers and Fock Hilbert Space -/

/-- The $n$-photon momentum space $(\mathbb{R}^3)^n$, modeled as functions from $\mathrm{Fin}\, n$
to the three-dimensional Euclidean space $\mathbb{R}^3$. -/
abbrev PhotonMomenta (n : ℕ) : Type := Fin n → EuclideanSpace ℝ (Fin 3)

/-- The configuration space $(\mathbb{R}^3)^n \times \mathbb{R}^3 \cong \mathbb{R}^{3n+3}$ of $n$
photon momenta $(\mathbf{k}_1, \dots, \mathbf{k}_n)$ paired with a single fermion momentum
$\mathbf{p}$. -/
abbrev ConfigSpace (n : ℕ) : Type := PhotonMomenta n × EuclideanSpace ℝ (Fin 3)

/-- The $n$-photon sector Hilbert space $L^2(\mathbb{R}^{3n+3}, \mathbb{C})$ with respect to
Lebesgue measure on `ConfigSpace n`. -/
abbrev SectorHilbert (n : ℕ) : Type := Lp ℂ 2 (volume : Measure (ConfigSpace n))

/-- The total Fock Hilbert space $\mathbf{H} = \bigoplus_{n=0}^\infty L^2(\mathbb{R}^{3n+3},
\mathbb{C})$, modeled as the $\ell^2$ Hilbert direct sum `lp SectorHilbert 2`. -/
abbrev FockHilbert : Type := lp SectorHilbert 2

/-- The single-sector state $\ket{\psi_n} = (0, \dots, 0, \psi_n, 0, \dots) \in \mathbf{H}$
concentrated in photon sector $n$. -/
def ketSector (n : ℕ) (ψn : SectorHilbert n) : FockHilbert := lp.single 2 n ψn

theorem ketSector_def (n : ℕ) (ψn : SectorHilbert n) : ketSector n ψn = lp.single 2 n ψn := by
  rfl

theorem ketSector_add (n : ℕ) (ψn φn : SectorHilbert n) :
    ketSector n (ψn + φn) = ketSector n ψn + ketSector n φn := by
  apply lp.ext; funext m
  change lp.single 2 n (ψn + φn) m = lp.single 2 n ψn m + lp.single 2 n φn m
  by_cases hm : n = m
  · subst hm; simp
  · simp [lp.single_apply, hm]

theorem ketSector_smul (n : ℕ) (c : ℂ) (ψn : SectorHilbert n) :
    ketSector n (c • ψn) = c • ketSector n ψn := by
  apply lp.ext; funext m
  change lp.single 2 n (c • ψn) m = c • lp.single 2 n ψn m
  by_cases hm : n = m
  · subst hm; simp
  · simp [lp.single_apply, hm]

@[simp]
theorem ketSector_apply_self (n : ℕ) (ψn : SectorHilbert n) : ketSector n ψn n = ψn :=
  lp.single_apply_self 2 n ψn

@[simp]
theorem ketSector_apply_of_ne {n m : ℕ} (ψn : SectorHilbert n) (h : m ≠ n) :
    ketSector n ψn m = 0 := by
  simp [ketSector, lp.single_apply, h.symm]

@[simp]
theorem ketSector_zero (n : ℕ) : ketSector n 0 = 0 := lp.single_zero 2 n

@[simp]
theorem norm_ketSector (n : ℕ) (ψn : SectorHilbert n) : ‖ketSector n ψn‖ = ‖ψn‖ :=
  lp.norm_single (by norm_num) n ψn

@[simp]
theorem inner_ketSector_left (n : ℕ) (ψn : SectorHilbert n) (φ : FockHilbert) :
    inner ℂ (ketSector n ψn) φ = inner ℂ ψn (φ n) :=
  lp.inner_single_left n ψn φ

@[simp]
theorem inner_ketSector_right (n : ℕ) (ψ : FockHilbert) (φn : SectorHilbert n) :
    inner ℂ ψ (ketSector n φn) = inner ℂ (ψ n) φn :=
  lp.inner_single_right n φn ψ

/-- The inner product on the Fock Hilbert space $\mathbf{H}$ is the sum over all photon sectors
$n \in \mathbb{N}$ of the sector $L^2$ inner products. -/
theorem fock_inner_eq_tsum (ψ φ : FockHilbert) :
    inner ℂ ψ φ = ∑' n : ℕ, inner ℂ (ψ n) (φ n) :=
  lp.inner_eq_tsum ψ φ

/-- The inner product on the $n$-photon sector Hilbert space $L^2(\mathbb{R}^{3n+3}, \mathbb{C})$
is the Lebesgue integral $\int \overline{f(x)}\, g(x)\, dx$. -/
theorem sector_inner_eq_integral (n : ℕ) (f g : SectorHilbert n) :
    inner ℂ f g = ∫ x : ConfigSpace n, starRingEnd ℂ (f x) * g x := by
  simp only [L2.inner_def, RCLike.inner_apply, mul_comm]

/-- For every state $\psi \in \mathbf{H}$, the sequence of squared sector norms $\|\psi_n\|^2$ is
summable. -/
theorem summable_fock_norm_sq (ψ : FockHilbert) : Summable (fun n : ℕ ↦ ‖ψ n‖ ^ 2) := by
  simpa using (lp.memℓp ψ).summable (by simp : 0 < (2 : ℝ≥0∞).toReal)

/-- The squared norm of any state $\psi \in \mathbf{H}$ is the series sum of its squared sector
norms $\sum_{n=0}^\infty \|\psi_n\|^2$. -/
theorem fock_norm_sq_eq_tsum (ψ : FockHilbert) : ‖ψ‖ ^ 2 = ∑' n : ℕ, ‖ψ n‖ ^ 2 := by
  calc
    ‖ψ‖ ^ 2 = ‖ψ‖ ^ (2 : ℝ≥0∞).toReal := by norm_cast
    _ = ∑' n : ℕ, ‖ψ n‖ ^ (2 : ℝ≥0∞).toReal := lp.norm_rpow_eq_tsum (by simp) ψ
    _ = ∑' n : ℕ, ‖ψ n‖ ^ 2 := by norm_cast

/-! ### 2. Coordinate Operations and Measure Preservation -/

/-- Deletion of the $i$-th photon momentum coordinate:
$(\mathbf{k}_1, \dots, \widehat{\mathbf{k}_i}, \dots, \mathbf{k}_{n+1}) \in (\mathbb{R}^3)^n$. -/
def removeCoord {n : ℕ} (i : Fin (n + 1)) (k : PhotonMomenta (n + 1)) : PhotonMomenta n :=
  i.removeNth k

/-- Insertion of a photon momentum $\mathbf{q} \in \mathbb{R}^3$ at index $i$:
$(\mathbf{k}_1, \dots, \mathbf{k}_{i-1}, \mathbf{q}, \mathbf{k}_i, \dots, \mathbf{k}_n) \in
(\mathbb{R}^3)^{n+1}$. -/
def insertCoord {n : ℕ} (i : Fin (n + 1)) (q : EuclideanSpace ℝ (Fin 3)) (k : PhotonMomenta n) :
    PhotonMomenta (n + 1) :=
  i.insertNth q k

/-- Permutation of photon momentum coordinates by $\sigma \in \mathrm{Perm}(\mathrm{Fin}\, n)$:
$(\mathbf{k}_{\sigma(1)}, \dots, \mathbf{k}_{\sigma(n)})$. -/
def permCoord {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : PhotonMomenta n) : PhotonMomenta n := k ∘ σ

theorem removeCoord_def {n : ℕ} (i : Fin (n + 1)) (k : PhotonMomenta (n + 1)) :
    removeCoord i k = i.removeNth k := by rfl

theorem insertCoord_def {n : ℕ} (i : Fin (n + 1)) (q : EuclideanSpace ℝ (Fin 3))
    (k : PhotonMomenta n) : insertCoord i q k = i.insertNth q k := by rfl

theorem permCoord_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : PhotonMomenta n) :
    permCoord σ k = k ∘ σ := by rfl

@[simp]
theorem removeCoord_apply {n : ℕ} (i : Fin (n + 1)) (k : PhotonMomenta (n + 1)) (j : Fin n) :
    removeCoord i k j = k (i.succAbove j) := by
  unfold removeCoord; rfl

@[simp]
theorem insertCoord_apply_self {n : ℕ} (i : Fin (n + 1)) (q : EuclideanSpace ℝ (Fin 3))
    (k : PhotonMomenta n) : insertCoord i q k i = q := by
  unfold insertCoord
  exact i.insertNth_apply_same (α := fun _ ↦ EuclideanSpace ℝ (Fin 3)) q k

@[simp]
theorem insertCoord_apply_succAbove {n : ℕ} (i : Fin (n + 1)) (q : EuclideanSpace ℝ (Fin 3))
    (k : PhotonMomenta n) (j : Fin n) : insertCoord i q k (i.succAbove j) = k j := by
  unfold insertCoord
  exact i.insertNth_apply_succAbove (α := fun _ ↦ EuclideanSpace ℝ (Fin 3)) q k j

@[simp]
theorem removeCoord_insertCoord_self {n : ℕ} (i : Fin (n + 1)) (q : EuclideanSpace ℝ (Fin 3))
    (k : PhotonMomenta n) : removeCoord i (insertCoord i q k) = k := by
  unfold removeCoord insertCoord
  exact i.removeNth_insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin 3)) q k

@[simp]
theorem insertCoord_removeCoord {n : ℕ} (i : Fin (n + 1)) (k : PhotonMomenta (n + 1)) :
    insertCoord i (k i) (removeCoord i k) = k := by
  unfold removeCoord insertCoord
  exact i.insertNth_self_removeNth k

@[simp]
theorem removeCoord_last {n : ℕ} (k : PhotonMomenta (n + 1)) :
    removeCoord (Fin.last n) k = Fin.init k := by
  funext j; simp [Fin.init]

@[simp]
theorem permCoord_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : PhotonMomenta n) (i : Fin n) :
    permCoord σ k i = k (σ i) := by
  unfold permCoord; rfl

@[simp]
theorem permCoord_refl {n : ℕ} (k : PhotonMomenta n) :
    permCoord (Equiv.refl (Fin n)) k = k := by
  unfold permCoord; rfl

@[simp]
theorem permCoord_trans {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (k : PhotonMomenta n) :
    permCoord σ (permCoord τ k) = permCoord (σ.trans τ) k := by
  unfold permCoord; rfl

theorem permCoord_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : PhotonMomenta n) :
    permCoord σ.symm (permCoord σ k) = k := by
  funext i; simp

theorem permCoord_self_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : PhotonMomenta n) :
    permCoord σ (permCoord σ.symm k) = k := by
  funext i; simp

/-- Splitting the $i$-th photon coordinate off `PhotonMomenta (n + 1)` preserves Lebesgue
measure. -/
theorem measurePreserving_piFinSuccAbove_photonMomenta {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ EuclideanSpace ℝ (Fin 3)) i)
      volume volume :=
  volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ EuclideanSpace ℝ (Fin 3)) i

/-- Inserting a photon momentum coordinate at index $i$ preserves Lebesgue measure. -/
theorem measurePreserving_insertCoord {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving
      (fun p : EuclideanSpace ℝ (Fin 3) × PhotonMomenta n ↦ insertCoord i p.1 p.2)
      volume volume :=
  (measurePreserving_piFinSuccAbove_photonMomenta i).symm

/-- Permuting the photon momentum coordinates by $\sigma \in \mathrm{Perm}(\mathrm{Fin}\, n)$
preserves Lebesgue measure. -/
theorem measurePreserving_permCoord {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (permCoord σ) volume volume := by
  convert volume_measurePreserving_piCongrLeft
    (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 3)) σ.symm using 1
  funext k i
  simp [permCoord, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

/-- The momentum-conservation shear and coordinate-insertion map
$((k, p), q) \mapsto (\mathrm{insertCoord}\, i\, q\, k, p - q)$ from
$\mathrm{ConfigSpace}\, n \times \mathbb{R}^3$ to $\mathrm{ConfigSpace}\, (n + 1)$ preserves
Lebesgue measure. -/
theorem measurePreserving_insertCoord_sub {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving
      (fun xq : ConfigSpace n × EuclideanSpace ℝ (Fin 3) ↦
        (insertCoord i xq.2 xq.1.1, xq.1.2 - xq.2))
      volume volume := by
  have h1 : MeasurePreserving
      (fun qx : EuclideanSpace ℝ (Fin 3) × ConfigSpace n ↦ (qx.1, (qx.2.1, qx.2.2 - qx.1)))
      volume volume := by
    refine (MeasurePreserving.id volume).skew_product
      (g := fun q (kp : ConfigSpace n) ↦ (kp.1, kp.2 - q)) (by fun_prop) (ae_of_all _ fun q ↦ ?_)
    exact ((MeasurePreserving.id volume).prod (measurePreserving_sub_right volume q)).map_eq
  have h2 : MeasurePreserving
      (fun x : (EuclideanSpace ℝ (Fin 3) × PhotonMomenta n) × EuclideanSpace ℝ (Fin 3) ↦
        (insertCoord i x.1.1 x.1.2, x.2)) volume volume :=
    (measurePreserving_insertCoord i).prod (MeasurePreserving.id volume)
  exact (h2.comp volume_preserving_prodAssoc.symm).comp (h1.comp measurePreserving_swap)

/-- The momentum-conservation shear and coordinate-splitting map
$(k, p) \mapsto ((\mathrm{removeCoord}\, i\, k, p + k_i), k_i)$ from
$\mathrm{ConfigSpace}\, (n + 1)$ to $\mathrm{ConfigSpace}\, n \times \mathbb{R}^3$ preserves
Lebesgue measure. -/
theorem measurePreserving_removeCoord_add_prod {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving
      (fun x : ConfigSpace (n + 1) ↦ ((removeCoord i x.1, x.2 + x.1 i), x.1 i))
      volume volume := by
  have h1 : MeasurePreserving
      (fun x : ConfigSpace (n + 1) ↦ ((x.1 i, removeCoord i x.1), x.2)) volume volume :=
    (measurePreserving_piFinSuccAbove_photonMomenta i).prod (MeasurePreserving.id volume)
  have h2 : MeasurePreserving
      (fun qx : EuclideanSpace ℝ (Fin 3) × ConfigSpace n ↦ (qx.1, (qx.2.1, qx.2.2 + qx.1)))
      volume volume := by
    refine (MeasurePreserving.id volume).skew_product
      (g := fun q (kp : ConfigSpace n) ↦ (kp.1, kp.2 + q)) (by fun_prop) (ae_of_all _ fun q ↦ ?_)
    exact ((MeasurePreserving.id volume).prod (measurePreserving_add_right volume q)).map_eq
  exact measurePreserving_swap.comp (h2.comp (volume_preserving_prodAssoc.comp h1))

/-- The coordinate-removal and momentum-recoil map
$(k, p) \mapsto (\mathrm{removeCoord}\, i\, k, p + k_i)$ from $\mathrm{ConfigSpace}\, (n + 1)$ to
$\mathrm{ConfigSpace}\, n$ is quasi-measure-preserving with respect to Lebesgue measure. -/
theorem quasiMeasurePreserving_removeCoord_add {n : ℕ} (i : Fin (n + 1)) :
    QuasiMeasurePreserving
      (fun x : ConfigSpace (n + 1) ↦ (removeCoord i x.1, x.2 + x.1 i)) volume volume :=
  (measurePreserving_removeCoord_add_prod i).quasiMeasurePreserving.fst

/-! ### 3. Pointwise Operators
  $\hat A^+_{n-1}$, $\hat A^-_n$, $\hat A^+_{n-1,l}$, $\hat A^-_{n,l}$, $\hat A$ -/

/-- The $i$-th summand $\hat A^+_{n, i}$ of the photon creation operator:
$(\hat A^+_{n, i} f)(\mathbf{k}_1, \dots, \mathbf{k}_{n+1}; \mathbf{p}) =
\frac{1}{\sqrt{n+1}\sqrt{|\mathbf{k}_i|}}
f(\mathbf{k}_1, \dots, \widehat{\mathbf{k}_i}, \dots, \mathbf{k}_{n+1};
\mathbf{p} + \mathbf{k}_i)$. -/
def aPlusTerm (n : ℕ) (i : Fin (n + 1)) (f : ConfigSpace n → ℂ)
    (x : ConfigSpace (n + 1)) : ℂ :=
  ((Real.sqrt (n + 1 : ℝ) * Real.sqrt ‖x.1 i‖)⁻¹ : ℝ) * f (removeCoord i x.1, x.2 + x.1 i)

/-- The photon creation operator $\hat A^+_n$ from sector $n$ to sector $n + 1$:
$\hat A^+_n f = \sum_{i=1}^{n+1} \hat A^+_{n, i} f$. -/
def aPlusSector (n : ℕ) (f : ConfigSpace n → ℂ) (x : ConfigSpace (n + 1)) : ℂ :=
  ∑ i : Fin (n + 1), aPlusTerm n i f x

/-- The $i$-th summand $\hat A^-_{n+1, i}$ of the photon annihilation operator:
$(\hat A^-_{n+1, i} f)(\mathbf{k}_1, \dots, \mathbf{k}_n; \mathbf{p}) =
\frac{1}{\sqrt{n+1}} \int_{\mathbb{R}^3} \frac{1}{\sqrt{|\mathbf{q}|}}
f(\mathbf{k}_1, \dots, \mathbf{k}_{i-1}, \mathbf{q}, \mathbf{k}_i, \dots, \mathbf{k}_n;
\mathbf{p} - \mathbf{q})\, d\mathbf{q}$. -/
def aMinusTerm (n : ℕ) (i : Fin (n + 1)) (f : ConfigSpace (n + 1) → ℂ)
    (x : ConfigSpace n) : ℂ :=
  ((Real.sqrt (n + 1 : ℝ))⁻¹ : ℝ) *
    ∫ q : EuclideanSpace ℝ (Fin 3),
      ((Real.sqrt ‖q‖)⁻¹ : ℝ) * f (insertCoord i q x.1, x.2 - q)

/-- The photon annihilation operator $\hat A^-_{n+1}$ from sector $n + 1$ to sector $n$:
$\hat A^-_{n+1} f = \sum_{i=1}^{n+1} \hat A^-_{n+1, i} f$. -/
def aMinusSector (n : ℕ) (f : ConfigSpace (n + 1) → ℂ) (x : ConfigSpace n) : ℂ :=
  ∑ i : Fin (n + 1), aMinusTerm n i f x

theorem aPlusTerm_apply (n : ℕ) (i : Fin (n + 1)) (f : ConfigSpace n → ℂ)
    (x : ConfigSpace (n + 1)) :
    aPlusTerm n i f x =
      ((Real.sqrt (n + 1 : ℝ) * Real.sqrt ‖x.1 i‖)⁻¹ : ℝ) *
        f (removeCoord i x.1, x.2 + x.1 i) := by
  rfl

theorem aPlusSector_apply (n : ℕ) (f : ConfigSpace n → ℂ) (x : ConfigSpace (n + 1)) :
    aPlusSector n f x = ∑ i : Fin (n + 1), aPlusTerm n i f x := by
  rfl

theorem aMinusTerm_apply (n : ℕ) (i : Fin (n + 1)) (f : ConfigSpace (n + 1) → ℂ)
    (x : ConfigSpace n) :
    aMinusTerm n i f x =
      ((Real.sqrt (n + 1 : ℝ))⁻¹ : ℝ) *
        ∫ q : EuclideanSpace ℝ (Fin 3),
          ((Real.sqrt ‖q‖)⁻¹ : ℝ) * f (insertCoord i q x.1, x.2 - q) := by
  rfl

theorem aMinusSector_apply (n : ℕ) (f : ConfigSpace (n + 1) → ℂ) (x : ConfigSpace n) :
    aMinusSector n f x = ∑ i : Fin (n + 1), aMinusTerm n i f x := by
  rfl

/-- The full formal Dirac interaction operator $\hat A = \hat A^+ + \hat A^-$ acting on a sequence
of sector functions $\psi = (\psi_0, \psi_1, \dots)$. -/
def aOpSector (ψ : ∀ n, ConfigSpace n → ℂ) : ∀ n, ConfigSpace n → ℂ
  | 0 => aMinusSector 0 (ψ 1)
  | n + 1 => fun x ↦ aPlusSector n (ψ n) x + aMinusSector (n + 1) (ψ (n + 2)) x

@[simp]
theorem aOpSector_zero (ψ : ∀ n, ConfigSpace n → ℂ) :
    aOpSector ψ 0 = aMinusSector 0 (ψ 1) := by
  unfold aOpSector; rfl

@[simp]
theorem aOpSector_succ (ψ : ∀ n, ConfigSpace n → ℂ) (n : ℕ) (x : ConfigSpace (n + 1)) :
    aOpSector ψ (n + 1) x = aPlusSector n (ψ n) x + aMinusSector (n + 1) (ψ (n + 2)) x := by
  unfold aOpSector; rfl

/-- `aPlusTerm n i` preserves `AEStronglyMeasurable`. -/
theorem AEStronglyMeasurable.aPlusTerm {n : ℕ} (i : Fin (n + 1)) {f : ConfigSpace n → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (aPlusTerm n i f) volume := by
  unfold Papers.arxiv_2311_12870.aPlusTerm
  have hweight : Measurable (fun x : ConfigSpace (n + 1) ↦
      (((Real.sqrt (n + 1 : ℝ) * Real.sqrt ‖x.1 i‖)⁻¹ : ℝ) : ℂ)) := by fun_prop
  exact hweight.aestronglyMeasurable.mul
    (hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_removeCoord_add i))

/-- `aPlusSector n` preserves `AEStronglyMeasurable`. -/
theorem AEStronglyMeasurable.aPlusSector {n : ℕ} {f : ConfigSpace n → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (aPlusSector n f) volume := by
  unfold Papers.arxiv_2311_12870.aPlusSector
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    AEStronglyMeasurable.aPlusTerm i hf

/-- `aMinusTerm n i` preserves `AEStronglyMeasurable`. -/
theorem AEStronglyMeasurable.aMinusTerm {n : ℕ} (i : Fin (n + 1)) {f : ConfigSpace (n + 1) → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (aMinusTerm n i f) volume := by
  unfold Papers.arxiv_2311_12870.aMinusTerm
  have hcomp : AEStronglyMeasurable
      (fun xq : ConfigSpace n × EuclideanSpace ℝ (Fin 3) ↦
        (((Real.sqrt ‖xq.2‖)⁻¹ : ℝ) : ℂ) * f (insertCoord i xq.2 xq.1.1, xq.1.2 - xq.2))
      (volume.prod volume) := by
    have hw : Measurable (fun xq : ConfigSpace n × EuclideanSpace ℝ (Fin 3) ↦
        (((Real.sqrt ‖xq.2‖)⁻¹ : ℝ) : ℂ)) := by fun_prop
    exact hw.aestronglyMeasurable.mul
      (hf.comp_measurePreserving (measurePreserving_insertCoord_sub i))
  exact aestronglyMeasurable_const.mul hcomp.integral_prod_right'

/-- `aMinusSector n` preserves `AEStronglyMeasurable`. -/
theorem AEStronglyMeasurable.aMinusSector {n : ℕ} {f : ConfigSpace (n + 1) → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (aMinusSector n f) volume := by
  unfold Papers.arxiv_2311_12870.aMinusSector
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    AEStronglyMeasurable.aMinusTerm i hf

/-- `aPlusTerm n i` respects almost-everywhere equality. -/
theorem aPlusTerm_congr_ae {n : ℕ} (i : Fin (n + 1)) {f g : ConfigSpace n → ℂ}
    (hfg : f =ᵐ[volume] g) :
    aPlusTerm n i f =ᵐ[volume] aPlusTerm n i g := by
  filter_upwards [(quasiMeasurePreserving_removeCoord_add i).ae_eq_comp hfg] with x hx
  simp only [aPlusTerm, Function.comp_apply] at hx ⊢
  rw [hx]

/-- `aPlusSector n` respects almost-everywhere equality. -/
theorem aPlusSector_congr_ae {n : ℕ} {f g : ConfigSpace n → ℂ}
    (hfg : f =ᵐ[volume] g) :
    aPlusSector n f =ᵐ[volume] aPlusSector n g := by
  filter_upwards [eventually_all.mpr fun i : Fin (n + 1) ↦ aPlusTerm_congr_ae i hfg] with x hx
  exact Finset.sum_congr rfl fun i _ ↦ hx i

/-- `aMinusTerm n i` respects almost-everywhere equality. -/
theorem aMinusTerm_congr_ae {n : ℕ} (i : Fin (n + 1)) {f g : ConfigSpace (n + 1) → ℂ}
    (hfg : f =ᵐ[volume] g) :
    aMinusTerm n i f =ᵐ[volume] aMinusTerm n i g := by
  have hcomp := (measurePreserving_insertCoord_sub i).quasiMeasurePreserving.ae_eq_comp hfg
  filter_upwards [ae_ae_of_ae_prod hcomp] with x hx
  simp only [aMinusTerm]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hx] with q hq
  simp only [Function.comp_apply] at hq
  rw [hq]

/-- `aMinusSector n` respects almost-everywhere equality. -/
theorem aMinusSector_congr_ae {n : ℕ} {f g : ConfigSpace (n + 1) → ℂ}
    (hfg : f =ᵐ[volume] g) :
    aMinusSector n f =ᵐ[volume] aMinusSector n g := by
  filter_upwards [eventually_all.mpr fun i : Fin (n + 1) ↦ aMinusTerm_congr_ae i hfg] with x hx
  exact Finset.sum_congr rfl fun i _ ↦ hx i

/-- `aOpSector` respects sectorwise almost-everywhere equality. -/
theorem aOpSector_congr_ae {ψ φ : ∀ n, ConfigSpace n → ℂ}
    (h : ∀ n, ψ n =ᵐ[volume] φ n) (n : ℕ) :
    aOpSector ψ n =ᵐ[volume] aOpSector φ n := by
  cases n with
  | zero => exact aMinusSector_congr_ae (h 1)
  | succ n => exact (aPlusSector_congr_ae (h n)).add (aMinusSector_congr_ae (h (n + 2)))

/-! ### 4. Support Sets $p_n$, $E_n$, $\mathcal{S}$, $F_n$ and the Key Disjointness Theorem -/

/-- The growth weight function $p_{n+1}(\mathbf{k}_1, \dots, \mathbf{k}_n) =
e^{n+1} \prod_{i=1}^n (|\mathbf{k}_i|^2 + 1)^2$ on $n$-photon momenta. -/
def pWeight (n : ℕ) (k : PhotonMomenta n) : ℝ :=
  Real.exp ((n + 1 : ℕ) : ℝ) * ∏ i : Fin n, (‖k i‖ ^ 2 + 1) ^ 2

/-- The discrete growth weight function $p'_{n+1}(i_1, \dots, i_n) =
e^{n+1} \prod_{j=1}^n (i_j^2 + 1)^2$ on $n$-tuples of natural numbers. -/
def pWeightNat (n : ℕ) (i : Fin n → ℕ) : ℝ :=
  Real.exp ((n + 1 : ℕ) : ℝ) * ∏ j : Fin n, ((i j : ℝ) ^ 2 + 1) ^ 2

theorem pWeight_apply (n : ℕ) (k : PhotonMomenta n) :
    pWeight n k = Real.exp ((n + 1 : ℕ) : ℝ) * ∏ i : Fin n, (‖k i‖ ^ 2 + 1) ^ 2 := by
  rfl

theorem pWeightNat_apply (n : ℕ) (i : Fin n → ℕ) :
    pWeightNat n i = Real.exp ((n + 1 : ℕ) : ℝ) * ∏ j : Fin n, ((i j : ℝ) ^ 2 + 1) ^ 2 := by
  rfl

private theorem one_le_sq_norm_add_one_sq (v : EuclideanSpace ℝ (Fin 3)) :
    (1 : ℝ) ≤ (‖v‖ ^ 2 + 1) ^ 2 := by nlinarith [sq_nonneg ‖v‖]

private theorem one_le_prod_of_one_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, (1 : ℝ) ≤ f i) : (1 : ℝ) ≤ ∏ i ∈ s, f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.prod_cons]
    have h1 : 1 ≤ f a := hf a (Finset.mem_cons_self a s)
    have h2 : 1 ≤ ∏ i ∈ s, f i := ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    nlinarith

private theorem one_le_prod_sq_norm_add_one_sq (n : ℕ) (k : PhotonMomenta n) :
    (1 : ℝ) ≤ ∏ i : Fin n, (‖k i‖ ^ 2 + 1) ^ 2 :=
  one_le_prod_of_one_le Finset.univ _ fun i _ ↦ one_le_sq_norm_add_one_sq (k i)

/-- The growth weight $p_{n+1}(\mathbf{k})$ is bounded below by $e^{n+1}$. -/
theorem exp_le_pWeight (n : ℕ) (k : PhotonMomenta n) :
    Real.exp ((n + 1 : ℕ) : ℝ) ≤ pWeight n k :=
  le_mul_of_one_le_right (Real.exp_pos _).le (one_le_prod_sq_norm_add_one_sq n k)

/-- The growth weight $p_{n+1}(\mathbf{k})$ is strictly positive. -/
theorem pWeight_pos (n : ℕ) (k : PhotonMomenta n) : 0 < pWeight n k :=
  (Real.exp_pos _).trans_le (exp_le_pWeight n k)

/-- The growth weight $p_{n+1}(\mathbf{k})$ is invariant under permutations of the photon
momenta. -/
@[simp]
theorem pWeight_permCoord (n : ℕ) (σ : Equiv.Perm (Fin n)) (k : PhotonMomenta n) :
    pWeight n (permCoord σ k) = pWeight n k := by
  unfold pWeight permCoord
  congr 1
  exact Equiv.prod_comp σ (fun i ↦ (‖k i‖ ^ 2 + 1) ^ 2)

private theorem two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

private theorem two_lt_exp_succ_nat (n : ℕ) : (2 : ℝ) < Real.exp ((n + 1 : ℕ) : ℝ) := by
  have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  exact two_lt_exp_one.trans_le (Real.exp_le_exp.mpr h1)

/-- Each photon momentum norm $|\mathbf{k}_j|$ is strictly bounded by
$\frac{1}{2} p_{n+1}(\mathbf{k}_1, \dots, \mathbf{k}_n)$. -/
theorem norm_lt_pWeight_div_two (n : ℕ) (k : PhotonMomenta n) (j : Fin n) :
    ‖k j‖ < pWeight n k / 2 := by
  have hfactor : (‖k j‖ ^ 2 + 1) ^ 2 ≤ ∏ i : Fin n, (‖k i‖ ^ 2 + 1) ^ 2 := by
    classical
    rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin n ↦ (‖k i‖ ^ 2 + 1) ^ 2)
      (Finset.mem_univ j)]
    have hrest : (1 : ℝ) ≤ ∏ i ∈ Finset.univ.erase j, (‖k i‖ ^ 2 + 1) ^ 2 :=
      one_le_prod_of_one_le _ _ fun i _ ↦ one_le_sq_norm_add_one_sq (k i)
    exact le_mul_of_one_le_right (by positivity) hrest
  have hnorm : ‖k j‖ < (‖k j‖ ^ 2 + 1) ^ 2 := by
    nlinarith [sq_nonneg (‖k j‖ - 1), norm_nonneg (k j)]
  have hexp : (2 : ℝ) < Real.exp ((n + 1 : ℕ) : ℝ) := two_lt_exp_succ_nat n
  have h1 : (‖k j‖ ^ 2 + 1) ^ 2 ≥ 1 := one_le_sq_norm_add_one_sq (k j)
  unfold pWeight
  nlinarith

/-- Each photon momentum norm $|\mathbf{k}_j|$ is strictly bounded by
$\exp(p_{n+1}(\mathbf{k}_1, \dots, \mathbf{k}_n) / 2)$. -/
theorem norm_lt_exp_pWeight_div_two (n : ℕ) (k : PhotonMomenta n) (j : Fin n) :
    ‖k j‖ < Real.exp (pWeight n k / 2) := by
  have h2 : pWeight n k / 2 < Real.exp (pWeight n k / 2) := by
    linarith [Real.add_one_lt_exp (div_pos (pWeight_pos n k) zero_lt_two).ne']
  exact (norm_lt_pWeight_div_two n k j).trans h2

/-- Deleting any coordinate $i$ from $k \in (\mathbb{R}^3)^{n+1}$ drops the weight below half:
$p_{n+1}(\mathrm{removeCoord}\, i\, k) < \frac{1}{2} p_{n+2}(k)$. -/
theorem pWeight_removeCoord_lt_half (n : ℕ) (i : Fin (n + 1)) (k : PhotonMomenta (n + 1)) :
    pWeight n (removeCoord i k) < pWeight (n + 1) k / 2 := by
  have hprod : ∏ j : Fin (n + 1), (‖k j‖ ^ 2 + 1) ^ 2 =
      (‖k i‖ ^ 2 + 1) ^ 2 * ∏ j : Fin n, (‖removeCoord i k j‖ ^ 2 + 1) ^ 2 :=
    i.prod_univ_succAbove (fun j ↦ (‖k j‖ ^ 2 + 1) ^ 2)
  have hexp : Real.exp ((n + 1 + 1 : ℕ) : ℝ) = Real.exp 1 * Real.exp ((n + 1 : ℕ) : ℝ) := by
    push_cast; rw [add_comm ((n : ℝ) + 1) 1, Real.exp_add]
  have hrel : pWeight (n + 1) k =
      Real.exp 1 * (‖k i‖ ^ 2 + 1) ^ 2 * pWeight n (removeCoord i k) := by
    unfold pWeight; rw [hexp, hprod]; ring
  have hpos : 0 < pWeight n (removeCoord i k) := pWeight_pos n (removeCoord i k)
  have hfac : (1 : ℝ) ≤ (‖k i‖ ^ 2 + 1) ^ 2 := one_le_sq_norm_add_one_sq (k i)
  have hexp1 : (2 : ℝ) < Real.exp 1 := two_lt_exp_one
  have h2 : 2 < Real.exp 1 * (‖k i‖ ^ 2 + 1) ^ 2 := by nlinarith
  nlinarith

/-- The shell set $E_{n+1} \subseteq (\mathbb{R}^3)^{n+1}$ defined by
$e^{p_{n+1}(\mathbf{k}_1, \dots, \mathbf{k}_n)/2} < |\mathbf{k}_{n+1}| <
e^{p_{n+1}(\mathbf{k}_1, \dots, \mathbf{k}_n)}$. -/
def shellE (n : ℕ) : Set (PhotonMomenta (n + 1)) :=
  {k | Real.exp (pWeight n (Fin.init k) / 2) < ‖k (Fin.last n)‖ ∧
    ‖k (Fin.last n)‖ < Real.exp (pWeight n (Fin.init k))}

theorem mem_shellE_iff (n : ℕ) (k : PhotonMomenta (n + 1)) :
    k ∈ shellE n ↔
      Real.exp (pWeight n (Fin.init k) / 2) < ‖k (Fin.last n)‖ ∧
        ‖k (Fin.last n)‖ < Real.exp (pWeight n (Fin.init k)) :=
  Iff.rfl

/-- The shell set $E_{n+1}$ is measurable. -/
theorem MeasurableSet.shellE (n : ℕ) : MeasurableSet (Papers.arxiv_2311_12870.shellE n) := by
  have hcont_p : Continuous (fun k : PhotonMomenta (n + 1) ↦ pWeight n (Fin.init k)) := by
    unfold pWeight Fin.init; fun_prop
  have hcont_norm : Continuous (fun k : PhotonMomenta (n + 1) ↦ ‖k (Fin.last n)‖) :=
    continuous_norm.comp (continuous_apply (Fin.last n))
  exact ((isOpen_lt (Real.continuous_exp.comp (hcont_p.div_const 2)) hcont_norm).inter
    (isOpen_lt hcont_norm (Real.continuous_exp.comp hcont_p))).measurableSet

/-- For any $k \in E_{n+1}$, the last photon momentum satisfies $|\mathbf{k}_{n+1}| > 1$. -/
theorem one_lt_norm_last_of_mem_shellE {n : ℕ} {k : PhotonMomenta (n + 1)}
    (hk : k ∈ shellE n) : 1 < ‖k (Fin.last n)‖ := by
  have hpos : 0 < pWeight n (Fin.init k) / 2 := div_pos (pWeight_pos n (Fin.init k)) zero_lt_two
  have hexp : (1 : ℝ) < Real.exp (pWeight n (Fin.init k) / 2) := by
    simpa using Real.exp_lt_exp.mpr hpos
  exact hexp.trans hk.1

/-- For any $k \in E_{n+1}$ and $i \in \mathrm{Fin}\, n$, $|\mathbf{k}_i| < |\mathbf{k}_{n+1}|$. -/
theorem norm_castSucc_lt_norm_last_of_mem_shellE {n : ℕ} {k : PhotonMomenta (n + 1)}
    (hk : k ∈ shellE n) (i : Fin n) : ‖k i.castSucc‖ < ‖k (Fin.last n)‖ :=
  (norm_lt_exp_pWeight_div_two n (Fin.init k) i).trans hk.1

/-- For any $k \in E_{n+1}$ and $j \in \mathrm{Fin}\, (n + 1)$,
$|\mathbf{k}_j| \le |\mathbf{k}_{n+1}|$. -/
theorem norm_le_norm_last_of_mem_shellE {n : ℕ} {k : PhotonMomenta (n + 1)}
    (hk : k ∈ shellE n) (j : Fin (n + 1)) : ‖k j‖ ≤ ‖k (Fin.last n)‖ :=
  Fin.lastCases le_rfl (fun i ↦ (norm_castSucc_lt_norm_last_of_mem_shellE hk i).le) j

/-- In $E_{n+1}$, $\mathrm{Fin.last}\, n$ is the unique coordinate index with norm at least
$|\mathbf{k}_{n+1}|$. -/
theorem eq_last_of_mem_shellE_of_norm_le {n : ℕ} {k : PhotonMomenta (n + 1)}
    (hk : k ∈ shellE n) {j : Fin (n + 1)} (hj : ‖k (Fin.last n)‖ ≤ ‖k j‖) :
    j = Fin.last n := by
  cases j using Fin.lastCases with
  | last => rfl
  | cast i => exact False.elim ((norm_castSucc_lt_norm_last_of_mem_shellE hk i).not_ge hj)

/-- The permutation symmetrization operator $\mathcal{S} X = \{k \mid \exists \sigma \in
\mathrm{Perm}(\mathrm{Fin}\, n),\, k \circ \sigma \in X\}$. -/
def symmetrizeSet {n : ℕ} (X : Set (PhotonMomenta n)) : Set (PhotonMomenta n) :=
  {k | ∃ σ : Equiv.Perm (Fin n), permCoord σ k ∈ X}

theorem mem_symmetrizeSet_iff {n : ℕ} (X : Set (PhotonMomenta n)) (k : PhotonMomenta n) :
    k ∈ symmetrizeSet X ↔ ∃ σ : Equiv.Perm (Fin n), permCoord σ k ∈ X :=
  Iff.rfl

/-- Every set is contained in its permutation symmetrization $X \subseteq \mathcal{S} X$. -/
theorem self_subset_symmetrizeSet {n : ℕ} (X : Set (PhotonMomenta n)) : X ⊆ symmetrizeSet X :=
  fun _ hk ↦ ⟨Equiv.refl (Fin n), hk⟩

@[simp]
theorem symmetrizeSet_empty (n : ℕ) : symmetrizeSet (∅ : Set (PhotonMomenta n)) = ∅ := by
  ext k; simp [symmetrizeSet]

/-- The permutation symmetrization operator is idempotent:
$\mathcal{S}(\mathcal{S} X) = \mathcal{S} X$. -/
@[simp]
theorem symmetrizeSet_idem {n : ℕ} (X : Set (PhotonMomenta n)) :
    symmetrizeSet (symmetrizeSet X) = symmetrizeSet X := by
  ext k
  refine ⟨fun ⟨σ, τ, h⟩ ↦ ⟨τ.trans σ, by simpa [permCoord_trans] using h⟩,
    fun h ↦ self_subset_symmetrizeSet _ h⟩

/-- The permutation symmetrization operator is monotone with respect to set inclusion. -/
theorem symmetrizeSet_mono {n : ℕ} {X Y : Set (PhotonMomenta n)} (h : X ⊆ Y) :
    symmetrizeSet X ⊆ symmetrizeSet Y :=
  fun _ ⟨σ, hσ⟩ ↦ ⟨σ, h hσ⟩

/-- Membership in $\mathcal{S} X$ is invariant under coordinate permutations. -/
@[simp]
theorem mem_symmetrizeSet_permCoord {n : ℕ} (X : Set (PhotonMomenta n))
    (σ : Equiv.Perm (Fin n)) (k : PhotonMomenta n) :
    permCoord σ k ∈ symmetrizeSet X ↔ k ∈ symmetrizeSet X := by
  refine ⟨fun ⟨τ, hτ⟩ ↦ ⟨τ.trans σ, by simpa [permCoord_trans] using hτ⟩,
    fun ⟨τ, hτ⟩ ↦ ⟨τ.trans σ.symm, by simpa [permCoord, Function.comp_def] using hτ⟩⟩

/-- Preimage of $\mathcal{S} X$ under any coordinate permutation equals $\mathcal{S} X$. -/
@[simp]
theorem symmetrizeSet_permCoord {n : ℕ} (X : Set (PhotonMomenta n))
    (σ : Equiv.Perm (Fin n)) : permCoord σ ⁻¹' symmetrizeSet X = symmetrizeSet X := by
  ext k; exact mem_symmetrizeSet_permCoord X σ k

/-- If $X$ is permutation-symmetric ($\mathcal{S} X = X$), then so is its complement
($\mathcal{S} X^\complement = X^\complement$). -/
theorem symmetrizeSet_compl_of_symmetrizeSet_eq {n : ℕ} {X : Set (PhotonMomenta n)}
    (hX : symmetrizeSet X = X) : symmetrizeSet Xᶜ = Xᶜ := by
  ext k
  refine ⟨fun ⟨σ, hσ⟩ hk ↦ hσ ?_, fun hk ↦ self_subset_symmetrizeSet _ hk⟩
  rw [← hX] at hk ⊢
  exact (mem_symmetrizeSet_permCoord X σ k).mpr hk

/-- If $X$ is measurable, then its symmetrization $\mathcal{S} X$ is measurable. -/
theorem MeasurableSet.symmetrizeSet {n : ℕ} {X : Set (PhotonMomenta n)} (hX : MeasurableSet X) :
    MeasurableSet (Papers.arxiv_2311_12870.symmetrizeSet X) := by
  have heq : Papers.arxiv_2311_12870.symmetrizeSet X =
      ⋃ σ : Equiv.Perm (Fin n), permCoord σ ⁻¹' X := by
    ext k; simp [Papers.arxiv_2311_12870.symmetrizeSet]
  rw [heq]
  exact MeasurableSet.iUnion fun σ ↦ (measurePreserving_permCoord σ).measurable hX

/-- Extension of an $n$-photon momentum set $X \subseteq (\mathbb{R}^3)^n$ to
$X \times \mathbb{R}^3 \subseteq (\mathbb{R}^3)^{n+1}$ via the first $n$ coordinates
`Fin.init`. -/
def extendPhotonSet {n : ℕ} (X : Set (PhotonMomenta n)) : Set (PhotonMomenta (n + 1)) :=
  {k | Fin.init k ∈ X}

@[simp]
theorem mem_extendPhotonSet {n : ℕ} (X : Set (PhotonMomenta n)) (k : PhotonMomenta (n + 1)) :
    k ∈ extendPhotonSet X ↔ Fin.init k ∈ X := by
  unfold extendPhotonSet; rfl

@[simp]
theorem extendPhotonSet_empty (n : ℕ) : extendPhotonSet (∅ : Set (PhotonMomenta n)) = ∅ := by
  unfold extendPhotonSet; rfl

@[simp]
theorem extendPhotonSet_compl {n : ℕ} (X : Set (PhotonMomenta n)) :
    extendPhotonSet Xᶜ = (extendPhotonSet X)ᶜ := by
  unfold extendPhotonSet; rfl

/-- If $X \subseteq (\mathbb{R}^3)^n$ is measurable, then $X \times \mathbb{R}^3 \subseteq
(\mathbb{R}^3)^{n+1}$ is measurable. -/
theorem MeasurableSet.extendPhotonSet {n : ℕ} {X : Set (PhotonMomenta n)} (hX : MeasurableSet X) :
    MeasurableSet (Papers.arxiv_2311_12870.extendPhotonSet X) := by
  have hm : Measurable (Fin.init : PhotonMomenta (n + 1) → PhotonMomenta n) := by
    unfold Fin.init; fun_prop
  exact hm hX

/-- The recursive support sets $F_n \subseteq (\mathbb{R}^3)^n$: $F_0 = \emptyset$,
$F_1 = \emptyset$ (so $F_1^\complement = \mathbb{R}^3$), and for $n \ge 2$,
$F_n = \mathcal{S}((F_{n-1}^\complement \times \mathbb{R}^3) \cap E_n)$. -/
def setF : ∀ n : ℕ, Set (PhotonMomenta n)
  | 0 => ∅
  | 1 => ∅
  | n + 2 => symmetrizeSet (extendPhotonSet (setF (n + 1))ᶜ ∩ shellE (n + 1))

@[simp]
theorem setF_zero : setF 0 = ∅ := by unfold setF; rfl

@[simp]
theorem setF_one : setF 1 = ∅ := by unfold setF; rfl

theorem compl_setF_one : (setF 1)ᶜ = Set.univ := by simp

theorem setF_add_two (n : ℕ) :
    setF (n + 2) = symmetrizeSet (extendPhotonSet (setF (n + 1))ᶜ ∩ shellE (n + 1)) := by
  rw [setF]

/-- Every support set $F_n$ is measurable. -/
theorem MeasurableSet.setF : ∀ n : ℕ, MeasurableSet (Papers.arxiv_2311_12870.setF n)
  | 0 => by rw [setF_zero]; exact MeasurableSet.empty
  | 1 => by rw [setF_one]; exact MeasurableSet.empty
  | n + 2 => by
    rw [setF_add_two]
    exact MeasurableSet.symmetrizeSet
      ((MeasurableSet.extendPhotonSet (MeasurableSet.setF (n + 1)).compl).inter
        (MeasurableSet.shellE (n + 1)))

/-- Every support set $F_n$ is invariant under permutation symmetrization:
$\mathcal{S} F_n = F_n$. -/
@[simp]
theorem symmetrizeSet_setF : ∀ n : ℕ, symmetrizeSet (setF n) = setF n
  | 0 => by simp
  | 1 => by simp
  | _ + 2 => by rw [setF_add_two]; exact symmetrizeSet_idem _

/-- Every support-set complement $F_n^\complement$ is invariant under permutation symmetrization:
$\mathcal{S} F_n^\complement = F_n^\complement$. -/
@[simp]
theorem symmetrizeSet_compl_setF (n : ℕ) : symmetrizeSet (setF n)ᶜ = (setF n)ᶜ :=
  symmetrizeSet_compl_of_symmetrizeSet_eq (symmetrizeSet_setF n)

/-- Membership in $F_n$ is invariant under coordinate permutations. -/
@[simp]
theorem mem_setF_permCoord {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : PhotonMomenta n) :
    permCoord σ k ∈ setF n ↔ k ∈ setF n := by
  rw [← symmetrizeSet_setF n, mem_symmetrizeSet_permCoord]

/-- Equivalence between `Fin n` and `{x : Fin (n + 1) // x ≠ i}` given by `i.succAbove`. -/
private def succAboveSubtypeEquiv {n : ℕ} (i : Fin (n + 1)) :
    Fin n ≃ {x : Fin (n + 1) // x ≠ i} :=
  Equiv.ofBijective
    (fun j : Fin n ↦ ⟨i.succAbove j, i.succAbove_ne j⟩)
    ⟨fun _ _ h ↦ Fin.succAbove_right_injective (Subtype.ext_iff.mp h),
      fun ⟨_, hx⟩ ↦ let ⟨j, hj⟩ := Fin.exists_succAbove_eq hx; ⟨j, Subtype.ext hj⟩⟩

@[simp]
private theorem succAboveSubtypeEquiv_coe {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    ((succAboveSubtypeEquiv i j) : Fin (n + 1)) = i.succAbove j := rfl

/-- Deleting coordinate $r$ after permuting by $\tau$ equals permuting the coordinates after
deleting $\tau(r)$. -/
private theorem exists_perm_removeCoord_permCoord {n : ℕ}
    (τ : Equiv.Perm (Fin (n + 1))) (r : Fin (n + 1)) :
    ∃ e : Equiv.Perm (Fin n), ∀ k : PhotonMomenta (n + 1),
      removeCoord r (permCoord τ k) = permCoord e (removeCoord (τ r) k) := by
  let τSub : {x : Fin (n + 1) // x ≠ r} ≃ {y : Fin (n + 1) // y ≠ τ r} :=
    { toFun := fun x ↦ ⟨τ x.1, τ.injective.ne x.2⟩
      invFun := fun y ↦ ⟨τ.symm y.1, fun h ↦ y.2 (by simp [← h])⟩
      left_inv := fun x ↦ Subtype.ext (τ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (τ.apply_symm_apply y.1) }
  let e : Equiv.Perm (Fin n) :=
    (succAboveSubtypeEquiv r).trans (τSub.trans (succAboveSubtypeEquiv (τ r)).symm)
  refine ⟨e, fun k ↦ funext fun j ↦ ?_⟩
  have hj : (τ r).succAbove (e j) = τ (r.succAbove j) := by
    change ((succAboveSubtypeEquiv (τ r)
      ((succAboveSubtypeEquiv (τ r)).symm (τSub (succAboveSubtypeEquiv r j)))) : Fin (n + 1)) =
      τ (r.succAbove j)
    rw [Equiv.apply_symm_apply]; rfl
  simp only [removeCoord_apply, permCoord_apply, hj]

private theorem init_removeCoord_castSucc {n : ℕ} (m : Fin (n + 1))
    (k : PhotonMomenta (n + 2)) :
    Fin.init (removeCoord m.castSucc k) = removeCoord m (Fin.init k) := by
  funext j
  simp only [Fin.init, removeCoord_apply]
  congr 1; ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> rfl

/-- **Key Disjointness Theorem**: $F_n \times \mathbb{R}^3 \subseteq F_{n+1}^\complement$ for all
$n \in \mathbb{N}$ (nontrivial for $n \ge 2$, corresponding to $F_{m-1} \times \mathbb{R}^3
\subseteq F_m^\complement$ for $m \ge 3$). -/
theorem extendPhotonSet_setF_subset_compl (n : ℕ) :
    extendPhotonSet (setF n) ⊆ (setF (n + 1))ᶜ := by
  match n with
  | 0 => intro _ hk; exact False.elim hk
  | 1 => intro _ hk; exact False.elim hk
  | n + 2 =>
    intro k ⟨σ₀, hσ₀Compl, hσ₀E⟩ ⟨τ, hτCompl, hτE⟩
    set k' := permCoord σ₀ (Fin.init k)
    set k'' := permCoord τ k
    set m₀ := σ₀ (Fin.last (n + 1))
    obtain ⟨e₀, he₀⟩ := exists_perm_removeCoord_permCoord σ₀ (Fin.last (n + 1))
    obtain ⟨e₁, he₁⟩ := exists_perm_removeCoord_permCoord τ (Fin.last (n + 2))
    have hinit_k' : Fin.init k' = permCoord e₀ (removeCoord m₀ (Fin.init k)) := by
      rw [← removeCoord_last, he₀ (Fin.init k)]
    have hinit_k'' : Fin.init k'' = permCoord e₁ (removeCoord (τ (Fin.last (n + 2))) k) := by
      rw [← removeCoord_last, he₁ k]
    have hτ_last_aux : ∀ l : Fin (n + 3),
        τ (Fin.last (n + 2)) = l → l = Fin.last (n + 2) := by
      intro l
      refine Fin.lastCases (fun _ ↦ rfl) (fun m htl ↦ False.elim ?_) l
      have hm_eq_m₀ : m = m₀ := by
        have hle2 : ‖k m₀.castSucc‖ ≤ ‖k m.castSucc‖ := by
          have h := norm_le_norm_last_of_mem_shellE hτE (τ.symm m₀.castSucc)
          have hk''_last : k'' (Fin.last (n + 2)) = k m.castSucc := by simp [k'', htl]
          have hk''_m₀ : k'' (τ.symm m₀.castSucc) = k m₀.castSucc := by simp [k'']
          rwa [hk''_last, hk''_m₀] at h
        have h_eq := eq_last_of_mem_shellE_of_norm_le hσ₀E (j := σ₀.symm m) (by
          have hk'_last : k' (Fin.last (n + 1)) = k m₀.castSucc := by simp [k', m₀, Fin.init]
          have hk'_m : k' (σ₀.symm m) = k m.castSucc := by simp [k', Fin.init]
          rwa [hk'_last, hk'_m])
        exact σ₀.symm_apply_eq.mp h_eq
      subst hm_eq_m₀
      have hp_lt : pWeight (n + 1) (Fin.init k') < pWeight (n + 2) (Fin.init k'') / 2 := by
        rw [hinit_k', hinit_k'', htl, pWeight_permCoord, pWeight_permCoord,
          ← init_removeCoord_castSucc m₀ k, ← removeCoord_last]
        exact pWeight_removeCoord_lt_half (n + 1) (Fin.last (n + 1)) (removeCoord m₀.castSucc k)
      have hnorm_lt : ‖k m₀.castSucc‖ < Real.exp (pWeight (n + 1) (Fin.init k')) := by
        simpa [k', m₀, Fin.init] using hσ₀E.2
      have hnorm_gt : Real.exp (pWeight (n + 2) (Fin.init k'') / 2) < ‖k m₀.castSucc‖ := by
        have h1 := hτE.1
        have hk''_last : k'' (Fin.last (n + 2)) = k m₀.castSucc := by simp [k'', htl]
        rwa [hk''_last] at h1
      exact (hnorm_lt.trans ((Real.exp_lt_exp.mpr hp_lt).trans hnorm_gt)).false
    have hτ_last : τ (Fin.last (n + 2)) = Fin.last (n + 2) :=
      hτ_last_aux (τ (Fin.last (n + 2))) rfl
    have hinit_perm : Fin.init k'' = permCoord e₁ (Fin.init k) := by
      rw [hinit_k'', hτ_last, removeCoord_last]
    apply hτCompl
    change Fin.init k'' ∈ setF (n + 2)
    rw [hinit_perm, mem_setF_permCoord]
    exact ⟨σ₀, hσ₀Compl, hσ₀E⟩

/-- Symmetrized version of the key disjointness theorem:
$\mathcal{S}(F_n \times \mathbb{R}^3) \subseteq F_{n+1}^\complement$. -/
theorem symmetrizeSet_extendPhotonSet_setF_subset_compl (n : ℕ) :
    symmetrizeSet (extendPhotonSet (setF n)) ⊆ (setF (n + 1))ᶜ := by
  calc
    symmetrizeSet (extendPhotonSet (setF n)) ⊆ symmetrizeSet (setF (n + 1))ᶜ :=
      symmetrizeSet_mono (extendPhotonSet_setF_subset_compl n)
    _ = (setF (n + 1))ᶜ := symmetrizeSet_compl_setF (n + 1)

/-- If $k \in F_{n+1}$, then for every coordinate index $i \in \mathrm{Fin}\, (n + 1)$, deleting the
$i$-th coordinate yields a tuple outside $F_n$. -/
theorem removeCoord_notMem_setF_of_mem_setF {n : ℕ} {k : PhotonMomenta (n + 1)}
    (hk : k ∈ setF (n + 1)) (i : Fin (n + 1)) : removeCoord i k ∉ setF n := by
  intro hrem
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap (Fin.last n) i
  obtain ⟨e, he⟩ := exists_perm_removeCoord_permCoord σ (Fin.last n)
  have hinit : Fin.init (permCoord σ k) = permCoord e (removeCoord i k) := by
    simpa [σ, ← removeCoord_last] using he k
  have hmem : k ∈ symmetrizeSet (extendPhotonSet (setF n)) := by
    refine ⟨σ, ?_⟩
    change Fin.init (permCoord σ k) ∈ setF n
    rw [hinit, mem_setF_permCoord]; exact hrem
  exact symmetrizeSet_extendPhotonSet_setF_subset_compl n hmem hk

/-- Because $\mathrm{supp}(\hat A^+_n (1_{F_n \times \mathbb{R}^3} f)) \subseteq
F_{n+1}^\complement \times \mathbb{R}^3$, restricting $\hat A^+_n (1_{F_n \times \mathbb{R}^3} f)$
to $F_{n+1} \times \mathbb{R}^3$ produces the zero function. -/
theorem indicator_setF_aPlusSector_indicator_setF_eq_zero (n : ℕ) (f : ConfigSpace n → ℂ) :
    (setF (n + 1) ×ˢ Set.univ).indicator
      (aPlusSector n ((setF n ×ˢ Set.univ).indicator f)) = 0 := by
  ext x
  by_cases hx : x ∈ setF (n + 1) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3)))
  · rw [Set.indicator_of_mem hx, Pi.zero_apply, aPlusSector]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hnot : (removeCoord i x.1, x.2 + x.1 i) ∉
        setF n ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) :=
      fun hmem ↦ removeCoord_notMem_setF_of_mem_setF hx.1 i hmem.1
    simp [aPlusTerm, Set.indicator_of_notMem hnot]
  · simp [Set.indicator_of_notMem hx]

/-- On $F_{n+1} \times \mathbb{R}^3$, applying $\hat A^+_n$ to the truncated function
$1_{F_n^\complement \times \mathbb{R}^3} f$ agrees identically with applying $\hat A^+_n$ to $f$. -/
theorem indicator_setF_aPlusSector_indicator_compl_eq (n : ℕ) (f : ConfigSpace n → ℂ) :
    (setF (n + 1) ×ˢ Set.univ).indicator
      (aPlusSector n (((setF n)ᶜ ×ˢ Set.univ).indicator f)) =
    (setF (n + 1) ×ˢ Set.univ).indicator (aPlusSector n f) := by
  ext x
  by_cases hx : x ∈ setF (n + 1) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3)))
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, aPlusSector, aPlusSector]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmem : (removeCoord i x.1, x.2 + x.1 i) ∈
        (setF n)ᶜ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) :=
      ⟨removeCoord_notMem_setF_of_mem_setF hx.1 i, trivial⟩
    simp [aPlusTerm, Set.indicator_of_mem hmem]
  · simp [Set.indicator_of_notMem hx]

/-! ### 5. Operators $\hat 1_T$, $\hat 1_{T^\complement}$ and Domain Subsets
  $V$, $U$, $\mathrm{Dom}(\hat H_\mathrm{I})$ -/

/-- Pointwise multiplication by the indicator $1_{F_n \times \mathbb{R}^3}$ on sector $n$. -/
def indicatorT (n : ℕ) (f : ConfigSpace n → ℂ) : ConfigSpace n → ℂ :=
  (setF n ×ˢ Set.univ).indicator f

/-- Pointwise multiplication by the complementary indicator
$1_{F_n^\complement \times \mathbb{R}^3}$ on sector $n$. -/
def indicatorTCompl (n : ℕ) (f : ConfigSpace n → ℂ) : ConfigSpace n → ℂ :=
  ((setF n)ᶜ ×ˢ Set.univ).indicator f

@[simp]
theorem indicatorT_zero (n : ℕ) : indicatorT n (0 : ConfigSpace n → ℂ) = 0 := by
  ext x; simp [indicatorT]

@[simp]
theorem indicatorTCompl_zero (n : ℕ) : indicatorTCompl n (0 : ConfigSpace n → ℂ) = 0 := by
  ext x; simp [indicatorTCompl]

/-- Pointwise decomposition $1_{F_n^\complement \times \mathbb{R}^3} f +
1_{F_n \times \mathbb{R}^3} f = f$. -/
@[simp]
theorem indicatorTCompl_add_indicatorT (n : ℕ) (f : ConfigSpace n → ℂ) :
    indicatorTCompl n f + indicatorT n f = f := by
  ext x
  by_cases hx : x.1 ∈ setF n
  · have h1 : x ∈ setF n ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) := ⟨hx, trivial⟩
    have h2 : x ∉ (setF n)ᶜ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) := fun h ↦ h.1 hx
    simp [indicatorT, indicatorTCompl, Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
  · have h1 : x ∉ setF n ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) := fun h ↦ hx h.1
    have h2 : x ∈ (setF n)ᶜ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) := ⟨hx, trivial⟩
    simp [indicatorT, indicatorTCompl, Set.indicator_of_notMem h1, Set.indicator_of_mem h2]

private def projMeasurableSetSector (n : ℕ) (s : Set (ConfigSpace n)) (hs : MeasurableSet s) :
    SectorHilbert n →L[ℂ] SectorHilbert n :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (MemLp.indicator hs.nullMeasurableSet (Lp.memLp f)).toLp (s.indicator f)
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [
          MemLp.coeFn_toLp (MemLp.indicator hs.nullMeasurableSet (Lp.memLp (f + g))),
          Lp.coeFn_add ((MemLp.indicator hs.nullMeasurableSet (Lp.memLp f)).toLp (s.indicator f))
            ((MemLp.indicator hs.nullMeasurableSet (Lp.memLp g)).toLp (s.indicator g)),
          MemLp.coeFn_toLp (MemLp.indicator hs.nullMeasurableSet (Lp.memLp f)),
          MemLp.coeFn_toLp (MemLp.indicator hs.nullMeasurableSet (Lp.memLp g)),
          Lp.coeFn_add f g] with x hfg hadd hf hg hfg_in
        rw [hfg, hadd, Pi.add_apply, hf, hg]
        by_cases hxs : x ∈ s
        · simp only [Set.indicator_of_mem hxs, hfg_in, Pi.add_apply]
        · simp only [Set.indicator_of_notMem hxs, add_zero]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply]
        apply Lp.ext
        filter_upwards [
          MemLp.coeFn_toLp (MemLp.indicator hs.nullMeasurableSet (Lp.memLp (c • f))),
          Lp.coeFn_smul c
            ((MemLp.indicator hs.nullMeasurableSet (Lp.memLp f)).toLp (s.indicator f)),
          MemLp.coeFn_toLp (MemLp.indicator hs.nullMeasurableSet (Lp.memLp f)),
          Lp.coeFn_smul c f] with x hcf hsmul hf hcf_in
        by_cases hxs : x ∈ s <;> simp [hxs, hcf, hsmul, hf, hcf_in] }
    1
    (fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
        (eLpNorm_indicator_le f hs.nullMeasurableSet))

private theorem coeFn_projMeasurableSetSector (n : ℕ) (s : Set (ConfigSpace n))
    (hs : MeasurableSet s) (f : SectorHilbert n) :
    projMeasurableSetSector n s hs f =ᵐ[volume] s.indicator f :=
  MemLp.coeFn_toLp (MemLp.indicator hs.nullMeasurableSet (Lp.memLp f))

private theorem norm_projMeasurableSetSector_le (n : ℕ) (s : Set (ConfigSpace n))
    (hs : MeasurableSet s) (f : SectorHilbert n) :
    ‖projMeasurableSetSector n s hs f‖ ≤ ‖f‖ := by
  change ‖(MemLp.indicator hs.nullMeasurableSet (Lp.memLp f)).toLp (s.indicator f)‖ ≤ ‖f‖
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_indicator_le f hs.nullMeasurableSet)

/-- The continuous linear projection $f \mapsto 1_{F_n \times \mathbb{R}^3} f$ on the $n$-photon
sector Hilbert space $L^2(\mathbb{R}^{3n+3}, \mathbb{C})$. -/
def projTSector (n : ℕ) : SectorHilbert n →L[ℂ] SectorHilbert n :=
  projMeasurableSetSector n (setF n ×ˢ Set.univ)
    ((MeasurableSet.setF n).prod MeasurableSet.univ)

/-- The continuous linear projection $f \mapsto 1_{F_n^\complement \times \mathbb{R}^3} f$ on the
$n$-photon sector Hilbert space $L^2(\mathbb{R}^{3n+3}, \mathbb{C})$. -/
def projTComplSector (n : ℕ) : SectorHilbert n →L[ℂ] SectorHilbert n :=
  projMeasurableSetSector n ((setF n)ᶜ ×ˢ Set.univ)
    ((MeasurableSet.setF n).compl.prod MeasurableSet.univ)

theorem coeFn_projTSector (n : ℕ) (f : SectorHilbert n) :
    projTSector n f =ᵐ[volume] indicatorT n f :=
  coeFn_projMeasurableSetSector n (setF n ×ˢ Set.univ)
    ((MeasurableSet.setF n).prod MeasurableSet.univ) f

theorem coeFn_projTComplSector (n : ℕ) (f : SectorHilbert n) :
    projTComplSector n f =ᵐ[volume] indicatorTCompl n f :=
  coeFn_projMeasurableSetSector n ((setF n)ᶜ ×ˢ Set.univ)
    ((MeasurableSet.setF n).compl.prod MeasurableSet.univ) f

theorem norm_projTSector_le (n : ℕ) (f : SectorHilbert n) : ‖projTSector n f‖ ≤ ‖f‖ :=
  norm_projMeasurableSetSector_le n (setF n ×ˢ Set.univ)
    ((MeasurableSet.setF n).prod MeasurableSet.univ) f

theorem norm_projTComplSector_le (n : ℕ) (f : SectorHilbert n) : ‖projTComplSector n f‖ ≤ ‖f‖ :=
  norm_projMeasurableSetSector_le n ((setF n)ᶜ ×ˢ Set.univ)
    ((MeasurableSet.setF n).compl.prod MeasurableSet.univ) f

@[simp]
theorem projTComplSector_add_projTSector (n : ℕ) (f : SectorHilbert n) :
    projTComplSector n f + projTSector n f = f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (projTComplSector n f) (projTSector n f),
    coeFn_projTComplSector n f, coeFn_projTSector n f] with x hadd h1 h2
  rw [hadd, Pi.add_apply, h1, h2, ← Pi.add_apply, indicatorTCompl_add_indicatorT]

private def liftSectorContraction (P : ∀ n : ℕ, SectorHilbert n →L[ℂ] SectorHilbert n)
    (hP : ∀ n f, ‖P n f‖ ≤ ‖f‖) : FockHilbert →L[ℂ] FockHilbert :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ⟨fun n ↦ P n (ψ n), (lp.memℓp ψ).mono' fun n ↦ hP n (ψ n)⟩
      map_add' := fun ψ φ ↦ lp.ext (funext fun n ↦ (P n).map_add (ψ n) (φ n))
      map_smul' := fun c ψ ↦ lp.ext (funext fun n ↦ (P n).map_smul c (ψ n)) }
    1
    (fun ψ ↦ by rw [one_mul]; exact lp.norm_mono two_ne_zero fun n ↦ hP n (ψ n))

/-- The Fock-space indicator projection $\hat 1_T : \mathbf{H} \to \mathbf{H}$ acting sectorwise as
$\psi_n \mapsto 1_{F_n \times \mathbb{R}^3} \psi_n$. -/
def projT : FockHilbert →L[ℂ] FockHilbert :=
  liftSectorContraction projTSector norm_projTSector_le

/-- The Fock-space complementary indicator projection
$\hat 1_{T^\complement} : \mathbf{H} \to \mathbf{H}$ acting sectorwise as
$\psi_n \mapsto 1_{F_n^\complement \times \mathbb{R}^3} \psi_n$. -/
def projTCompl : FockHilbert →L[ℂ] FockHilbert :=
  liftSectorContraction projTComplSector norm_projTComplSector_le

@[simp]
theorem projT_apply (ψ : FockHilbert) (n : ℕ) : projT ψ n = projTSector n (ψ n) := by
  unfold projT liftSectorContraction; rfl

@[simp]
theorem projTCompl_apply (ψ : FockHilbert) (n : ℕ) :
    projTCompl ψ n = projTComplSector n (ψ n) := by
  unfold projTCompl liftSectorContraction; rfl

/-- Decomposition $\hat 1_{T^\complement} \psi + \hat 1_T \psi = \psi$ on $\mathbf{H}$. -/
@[simp]
theorem projTCompl_add_projT (ψ : FockHilbert) : projTCompl ψ + projT ψ = ψ :=
  lp.ext (funext fun n ↦ projTComplSector_add_projTSector n (ψ n))

/-- The $(n+1)$-photon sector function
$1_{F_{n+1} \times \mathbb{R}^3} \hat A^+_n (1_{F_n^\complement \times \mathbb{R}^3} \psi_n)$
entering the definition of the domain subset $V$. -/
def vSectorFn (ψ : FockHilbert) (n : ℕ) : ConfigSpace (n + 1) → ℂ :=
  indicatorT (n + 1) (aPlusSector n (indicatorTCompl n (ψ n)))

/-- By the key disjointness theorem, the inner truncation $1_{F_n^\complement \times \mathbb{R}^3}$
in `vSectorFn` is redundant:
$1_{F_{n+1} \times \mathbb{R}^3} \hat A^+_n (1_{F_n^\complement \times \mathbb{R}^3} \psi_n) =
1_{F_{n+1} \times \mathbb{R}^3} \hat A^+_n \psi_n$. -/
@[simp]
theorem vSectorFn_eq_indicatorT_aPlusSector (ψ : FockHilbert) (n : ℕ) :
    vSectorFn ψ n = indicatorT (n + 1) (aPlusSector n (ψ n)) :=
  indicator_setF_aPlusSector_indicator_compl_eq n (ψ n)

/-- Membership predicate for the subset $V \subseteq \mathbf{H}$ defined by
$\|\hat 1_T \hat A^+ \hat 1_{T^\complement} \psi\| < \infty$. -/
def inDomainV (ψ : FockHilbert) : Prop :=
  (∀ n : ℕ, MemLp (vSectorFn ψ n) 2 volume) ∧
    Summable (fun n : ℕ ↦ (eLpNorm (vSectorFn ψ n) 2 volume).toReal ^ 2)

/-- The $n$-photon sector function $(\hat A \psi)_n$ of a Fock state $\psi \in \mathbf{H}$. -/
def aOpFockFn (ψ : FockHilbert) (n : ℕ) : ConfigSpace n → ℂ :=
  aOpSector (fun k ↦ ψ k) n

/-- Membership predicate for the subset $U \subseteq \mathbf{H}$ defined by
$\|\hat A \psi\| < \infty$ (i.e. $\ket{\hat A \psi} \in \mathbf{H}$). -/
def inDomainU (ψ : FockHilbert) : Prop :=
  (∀ n : ℕ, MemLp (aOpFockFn ψ n) 2 volume) ∧
    Summable (fun n : ℕ ↦ (eLpNorm (aOpFockFn ψ n) 2 volume).toReal ^ 2)

/-- Membership predicate for the domain $\mathrm{Dom}(\hat H_\mathrm{I}) = V \cap U$ of the Dirac
interaction operator $\hat H_\mathrm{I}$. -/
def inDomainH (ψ : FockHilbert) : Prop :=
  inDomainV ψ ∧ inDomainU ψ

theorem indicatorT_def (n : ℕ) (f : ConfigSpace n → ℂ) :
    indicatorT n f = (setF n ×ˢ Set.univ).indicator f := by
  rfl

theorem indicatorT_apply (n : ℕ) (f : ConfigSpace n → ℂ) (x : ConfigSpace n) :
    indicatorT n f x = (setF n ×ˢ Set.univ).indicator f x := by
  rfl

theorem indicatorTCompl_def (n : ℕ) (f : ConfigSpace n → ℂ) :
    indicatorTCompl n f = ((setF n)ᶜ ×ˢ Set.univ).indicator f := by
  rfl

theorem indicatorTCompl_apply (n : ℕ) (f : ConfigSpace n → ℂ) (x : ConfigSpace n) :
    indicatorTCompl n f x = ((setF n)ᶜ ×ˢ Set.univ).indicator f x := by
  rfl

theorem vSectorFn_def (ψ : FockHilbert) (n : ℕ) :
    vSectorFn ψ n = indicatorT (n + 1) (aPlusSector n (indicatorTCompl n (ψ n))) := by
  rfl

theorem inDomainV_iff (ψ : FockHilbert) :
    inDomainV ψ ↔
      (∀ n : ℕ, MemLp (vSectorFn ψ n) 2 volume) ∧
        Summable (fun n : ℕ ↦ (eLpNorm (vSectorFn ψ n) 2 volume).toReal ^ 2) :=
  Iff.rfl

theorem aOpFockFn_def (ψ : FockHilbert) (n : ℕ) :
    aOpFockFn ψ n = aOpSector (fun k ↦ ψ k) n := by
  rfl

theorem aOpFockFn_apply (ψ : FockHilbert) (n : ℕ) (x : ConfigSpace n) :
    aOpFockFn ψ n x = aOpSector (fun k ↦ ψ k) n x := by
  rfl

theorem inDomainU_iff (ψ : FockHilbert) :
    inDomainU ψ ↔
      (∀ n : ℕ, MemLp (aOpFockFn ψ n) 2 volume) ∧
        Summable (fun n : ℕ ↦ (eLpNorm (aOpFockFn ψ n) 2 volume).toReal ^ 2) :=
  Iff.rfl

theorem inDomainH_iff (ψ : FockHilbert) :
    inDomainH ψ ↔ inDomainV ψ ∧ inDomainU ψ :=
  Iff.rfl

end Papers.arxiv_2311_12870
