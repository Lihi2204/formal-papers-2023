module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Renzi, Sonia Marfia, Giuseppe
   Tomassetti, Giuseppe Zurlo, "A discrete model for layered growth", arXiv:2309.14001 (v1),
   https://arxiv.org/abs/2309.14001. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equilibrium of an Incompatible Stack

Formulates the static equilibrium problem for a stack of `n` linear-elastic blocks with prescribed
inter-layer horizontal strain incompatibilities `δ : Fin (n - 1) → ℝ` and vertical lumped weights
`b : Fin n → ℝ`, for both weightless and heavy stacks.

## Main declarations

* `Papers.«arxiv-2309.14001».IsConstitutive`: two-dimensional isotropic Hooke's law relating
  horizontal and vertical stresses and strains.
* `Papers.«arxiv-2309.14001».IsCompatible`: inter-layer horizontal strain jump constraints.
* `Papers.«arxiv-2309.14001».IsWeightlessEquilibrium`: global horizontal balance and zero vertical
  stress for a weightless stack.
* `Papers.«arxiv-2309.14001».virtual_work_iff_weightless_equilibrium`: equivalence between
  weightless equilibrium and vanishing internal virtual work on admissible strain variations.
* `Papers.«arxiv-2309.14001».weightless_equilibrium_iff`: closed-form characterization and
  uniqueness of the elastic state of a weightless stack.
* `Papers.«arxiv-2309.14001».IsHeavyEquilibrium`: equilibrium equations for a heavy stack with
  lumped interface weights.
* `Papers.«arxiv-2309.14001».heavy_horizontal_stress_eq` and `heavy_equilibrium_iff`: closed-form
  characterization and uniqueness for a heavy incompatible stack.
* `Papers.«arxiv-2309.14001».heavy_horizontal_stress_eq_zero_iff`: stress-annihilation condition
  `δ_k = -(ν / E) * b_k`.

## Source correspondence

* Section 2.1 (`\eqref{1}`, `\eqref{eq:1}`): `constitutiveEx`, `constitutiveEy`,
  `IsConstitutive`, `IsCompatible`.
* Section 2.2 (`\eqref{2}`, `\eqref{3}`, `\eqref{4}`, `\eqref{4new}`):
  `IsWeightlessEquilibrium`, `virtualWork_of_admissible`,
  `virtual_work_iff_weightless_equilibrium`, `weightlessStressX`, `weightless_equilibrium_iff`,
  `weightless_uniform_incompatibility`, `weightless_uniform_sign`,
  `weightless_singular_incompatibility_twenty`.
* Section 2.3 and Appendix A (`\ref{AppA}`, `\eqref{555}`, `\eqref{6}`, `\eqref{778}`,
  `\eqref{4bis}`, `\eqref{eq:11}`, `\eqref{deltai}`): `IsHeavyEquilibrium`, `heavyStressY`,
  `heavyStressX`, `heavyStrainX`, `heavyStrainY`, `heavy_vertical_stress_iff`,
  `heavy_horizontal_stress_eq`, `heavy_closed_form_solves`, `heavy_equilibrium_iff`,
  `heavy_superposition`, `heavy_stress_independent_of_top_weight`,
  `heavy_uniform_stress_and_strain`, `heavy_horizontal_stress_eq_zero_iff`.
-/

namespace Papers.arxiv_2309_14001

public section

/-- Horizontal normal strain determined by Hooke's law `(σx - ν * σy) / E` (`\eqref{1}`). -/
noncomputable def constitutiveEx (E ν σx σy : ℝ) : ℝ :=
  (σx - ν * σy) / E

/-- Vertical normal strain determined by Hooke's law `(σy - ν * σx) / E` (`\eqref{1}`). -/
noncomputable def constitutiveEy (E ν σx σy : ℝ) : ℝ :=
  (σy - ν * σx) / E

@[simp]
lemma constitutiveEx_apply (E ν σx σy : ℝ) :
    constitutiveEx E ν σx σy = (σx - ν * σy) / E := by
  rw [constitutiveEx]

@[simp]
lemma constitutiveEy_apply (E ν σx σy : ℝ) :
    constitutiveEy E ν σx σy = (σy - ν * σx) / E := by
  rw [constitutiveEy]

/-- Linear-elastic isotropic constitutive relations across an `n`-block stack (`\eqref{1}`). -/
def IsConstitutive (n : ℕ) (E ν : ℝ) (σx σy εx εy : Fin n → ℝ) : Prop :=
  ∀ i : Fin n,
    εx i = constitutiveEx E ν (σx i) (σy i) ∧
    εy i = constitutiveEy E ν (σx i) (σy i)

lemma isConstitutive_def (n : ℕ) (E ν : ℝ) (σx σy εx εy : Fin n → ℝ) :
    IsConstitutive n E ν σx σy εx εy =
      ∀ i : Fin n,
        εx i = constitutiveEx E ν (σx i) (σy i) ∧
        εy i = constitutiveEy E ν (σx i) (σy i) := by
  rw [IsConstitutive]

/-- Inter-layer horizontal strain incompatibility constraints `εx_{k+1} - εx_k = δ_k`
(`\eqref{eq:1}`). -/
def IsCompatible (n : ℕ) (δ : Fin (n - 1) → ℝ) (εx : Fin n → ℝ) : Prop :=
  ∀ (k : ℕ) (hk : k + 1 < n),
    εx ⟨k + 1, hk⟩ - εx ⟨k, Nat.lt_of_succ_lt hk⟩ = δ ⟨k, Nat.lt_sub_of_add_lt hk⟩

lemma isCompatible_def (n : ℕ) (δ : Fin (n - 1) → ℝ) (εx : Fin n → ℝ) :
    IsCompatible n δ εx =
      ∀ (k : ℕ) (hk : k + 1 < n),
        εx ⟨k + 1, hk⟩ - εx ⟨k, Nat.lt_of_succ_lt hk⟩ = δ ⟨k, Nat.lt_sub_of_add_lt hk⟩ := by
  rw [IsCompatible]

/-- Equilibrium equations for a weightless stack: zero horizontal stress resultant and zero
vertical stress in every block (`\eqref{2}`). -/
def IsWeightlessEquilibrium (n : ℕ) (σx σy : Fin n → ℝ) : Prop :=
  (∑ i : Fin n, σx i = 0) ∧ ∀ i : Fin n, σy i = 0

lemma isWeightlessEquilibrium_def (n : ℕ) (σx σy : Fin n → ℝ) :
    IsWeightlessEquilibrium n σx σy =
      ((∑ i : Fin n, σx i = 0) ∧ ∀ i : Fin n, σy i = 0) := by
  rw [IsWeightlessEquilibrium]

/-- Internal virtual work `∑ i, σx_i * εxTil_i + ∑ i, σy_i * εyTil_i` associated to a virtual
strain variation `(εxTil, εyTil)`. -/
noncomputable def virtualWork (n : ℕ) (σx σy εxTil εyTil : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, σx i * εxTil i + ∑ i : Fin n, σy i * εyTil i

@[simp]
lemma virtualWork_apply (n : ℕ) (σx σy εxTil εyTil : Fin n → ℝ) :
    virtualWork n σx σy εxTil εyTil =
      ∑ i : Fin n, σx i * εxTil i + ∑ i : Fin n, σy i * εyTil i := by
  rw [virtualWork]

/-- A virtual horizontal strain field preserves fixed incompatibilities iff consecutive
blocks have equal horizontal virtual strain. -/
def IsAdmissibleVirtualStrainX (n : ℕ) (εxTil : Fin n → ℝ) : Prop :=
  ∀ (k : ℕ) (hk : k + 1 < n),
    εxTil ⟨k + 1, hk⟩ - εxTil ⟨k, Nat.lt_of_succ_lt hk⟩ = 0

lemma isAdmissibleVirtualStrainX_def (n : ℕ) (εxTil : Fin n → ℝ) :
    IsAdmissibleVirtualStrainX n εxTil =
      ∀ (k : ℕ) (hk : k + 1 < n),
        εxTil ⟨k + 1, hk⟩ - εxTil ⟨k, Nat.lt_of_succ_lt hk⟩ = 0 := by
  rw [IsAdmissibleVirtualStrainX]

private lemma admissible_virtual_strain_const {n : ℕ} {εxTil : Fin n → ℝ}
    (hadm : IsAdmissibleVirtualStrainX n εxTil) (hn : 0 < n) (i : Fin n) :
    εxTil i = εxTil ⟨0, hn⟩ := by
  obtain ⟨m, hm⟩ := i
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 := hadm m hm
    have h2 := ih (Nat.lt_of_succ_lt hm)
    linarith

/-- For any incompatibility-preserving virtual strain field, the horizontal virtual strain
factorizes out of the virtual work integral. -/
theorem virtualWork_of_admissible {n : ℕ} (hn : 0 < n) (σx σy εxTil εyTil : Fin n → ℝ)
    (hadm : IsAdmissibleVirtualStrainX n εxTil) :
    virtualWork n σx σy εxTil εyTil =
      (∑ i : Fin n, σx i) * εxTil ⟨0, hn⟩ + ∑ i : Fin n, σy i * εyTil i := by
  rw [virtualWork_apply]
  have hconst : ∀ i : Fin n, σx i * εxTil i = σx i * εxTil ⟨0, hn⟩ := fun i ↦ by
    rw [admissible_virtual_strain_const hadm hn i]
  simp_rw [hconst, ← Finset.sum_mul]

/-- Principle of virtual work for a weightless stack (`\eqref{2}`): weightless equilibrium is
equivalent to vanishing virtual work for all incompatibility-preserving virtual strains. -/
theorem virtual_work_iff_weightless_equilibrium (n : ℕ) (σx σy : Fin n → ℝ) :
    IsWeightlessEquilibrium n σx σy ↔
      ∀ εxTil εyTil : Fin n → ℝ,
        IsAdmissibleVirtualStrainX n εxTil → virtualWork n σx σy εxTil εyTil = 0 := by
  constructor
  · rintro ⟨hsum, hσy⟩ εxTil εyTil hadm
    rw [virtualWork_apply]
    have h2 : ∑ i : Fin n, σy i * εyTil i = 0 := by
      simp [hσy]
    rw [h2, add_zero]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hconst : ∀ i : Fin n, σx i * εxTil i = σx i * εxTil ⟨0, hn⟩ := fun i ↦ by
        rw [admissible_virtual_strain_const hadm hn i]
      simp_rw [hconst, ← Finset.sum_mul, hsum, zero_mul]
  · intro hvw
    refine ⟨?_, ?_⟩
    · have h0 := hvw (fun _ ↦ 1) (fun _ ↦ 0) (fun _ _ ↦ by simp)
      simpa [virtualWork_apply] using h0
    · intro i
      have hi := hvw (fun _ ↦ 0) (fun j ↦ if j = i then 1 else 0) (fun _ _ ↦ by simp)
      simpa [virtualWork_apply, mul_ite, mul_one, mul_zero] using hi

/-- Closed-form horizontal stress in a weightless stack with incompatibilities `δ`
(`\eqref{3}`). -/
noncomputable def weightlessStressX (n : ℕ) (E : ℝ) (δ : Fin (n - 1) → ℝ) (i : Fin n) : ℝ :=
  E * ((∑ k ∈ Finset.range i, if hk : k < n - 1 then δ ⟨k, hk⟩ else 0) -
       (1 / (n : ℝ)) * ∑ a ∈ Finset.range n,
         ∑ k ∈ Finset.range a, if hk : k < n - 1 then δ ⟨k, hk⟩ else 0)

@[simp]
lemma weightlessStressX_apply (n : ℕ) (E : ℝ) (δ : Fin (n - 1) → ℝ) (i : Fin n) :
    weightlessStressX n E δ i =
      E * ((∑ k ∈ Finset.range i, if hk : k < n - 1 then δ ⟨k, hk⟩ else 0) -
           (1 / (n : ℝ)) * ∑ a ∈ Finset.range n,
             ∑ k ∈ Finset.range a, if hk : k < n - 1 then δ ⟨k, hk⟩ else 0) := by
  rw [weightlessStressX]

private lemma prefix_sum_of_diff {n : ℕ} {f : Fin n → ℝ} {d : ℕ → ℝ}
    (hdiff : ∀ (k : ℕ) (hk : k + 1 < n), f ⟨k + 1, hk⟩ - f ⟨k, Nat.lt_of_succ_lt hk⟩ = d k)
    (hn : 0 < n) (i : Fin n) :
    f i = f ⟨0, hn⟩ + ∑ k ∈ Finset.range i, d k := by
  obtain ⟨m, hm⟩ := i
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' : m < n := Nat.lt_of_succ_lt hm
    have hstep := hdiff m hm
    have hind := ih hm'
    rw [Finset.sum_range_succ]
    linarith

private lemma sum_univ_fin_eq_sum_range_fun {n : ℕ} (g : ℕ → ℝ) :
    (∑ i : Fin n, g i) = ∑ i ∈ Finset.range n, g i := by
  rw [Fin.sum_univ_eq_sum_range]

/-- Double-sum exchange identity `∑_{a < n} ∑_{k < a} f k = ∑_{k < n - 1} (n - 1 - k) * f k`. -/
lemma sum_range_sum_range_eq (n : ℕ) (f : ℕ → ℝ) :
    (∑ a ∈ Finset.range n, ∑ k ∈ Finset.range a, f k) =
      ∑ k ∈ Finset.range (n - 1), ((n - 1 - k : ℕ) : ℝ) * f k := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hr : Finset.range m = insert (m - 1) (Finset.range (m - 1)) := by
        ext x
        simp only [Finset.mem_range, Finset.mem_insert]
        omega
      have hnot : m - 1 ∉ Finset.range (m - 1) := Finset.notMem_range_self
      conv_rhs => rw [hr, Finset.sum_insert hnot]
      conv_lhs =>
        arg 2
        rw [hr, Finset.sum_insert hnot]
      have hsub : m - (m - 1) = 1 := by omega
      rw [hsub, Nat.cast_one, one_mul]
      have hlhs : ∑ k ∈ Finset.range (m - 1), ((m - 1 - k : ℕ) : ℝ) * f k +
          (f (m - 1) + ∑ k ∈ Finset.range (m - 1), f k) =
          f (m - 1) + ∑ k ∈ Finset.range (m - 1), (((m - 1 - k : ℕ) : ℝ) + 1) * f k := by
        have hcongr : ∑ k ∈ Finset.range (m - 1), (((m - 1 - k : ℕ) : ℝ) + 1) * f k =
            ∑ k ∈ Finset.range (m - 1), (((m - 1 - k : ℕ) : ℝ) * f k + f k) :=
          Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hcongr, Finset.sum_add_distrib]
        ring
      rw [hlhs]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hcast : ((m - k : ℕ) : ℝ) = ((m - 1 - k : ℕ) : ℝ) + 1 := by
        have hnat : m - k = (m - 1 - k) + 1 := by omega
        exact_mod_cast hnat
      rw [hcast]

/-- Characterization and uniqueness of the elastic state of a weightless incompatible stack
(`\eqref{3}`). -/
theorem weightless_equilibrium_iff {n : ℕ} (hn : 0 < n) {E : ℝ} (hE : E ≠ 0) (ν : ℝ)
    (δ : Fin (n - 1) → ℝ) (σx σy εx εy : Fin n → ℝ) :
    (IsConstitutive n E ν σx σy εx εy ∧
      IsCompatible n δ εx ∧
      IsWeightlessEquilibrium n σx σy) ↔
    (σx = weightlessStressX n E δ ∧
      (∀ i : Fin n, σy i = 0) ∧
      (∀ i : Fin n, εx i = weightlessStressX n E δ i / E) ∧
      (∀ i : Fin n, εy i = -ν * weightlessStressX n E δ i / E)) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  constructor
  · rintro ⟨hconst, hcomp, hsum, hσy⟩
    have hdiff : ∀ (k : ℕ) (hk : k + 1 < n),
        σx ⟨k + 1, hk⟩ - σx ⟨k, Nat.lt_of_succ_lt hk⟩ =
          E * (if h : k < n - 1 then δ ⟨k, h⟩ else 0) := by
      intro k hk
      have hk1 : k < n - 1 := Nat.lt_sub_of_add_lt hk
      have hc := hcomp k hk
      have h1 := (hconst ⟨k + 1, hk⟩).1
      have h0 := (hconst ⟨k, Nat.lt_of_succ_lt hk⟩).1
      rw [constitutiveEx_apply, hσy] at h1
      rw [constitutiveEx_apply, hσy] at h0
      simp only [mul_zero, sub_zero] at h1 h0
      rw [h1, h0] at hc
      rw [dite_eq_left hk1]
      have hdiv : (σx ⟨k + 1, hk⟩ - σx ⟨k, Nat.lt_of_succ_lt hk⟩) / E = δ ⟨k, hk1⟩ := by
        rw [sub_div]
        linarith
      have hmul := (div_eq_iff hE).mp hdiv
      linarith
    have hpref : ∀ i : Fin n,
        σx i = σx ⟨0, hn⟩ + E * ∑ k ∈ Finset.range i, if h : k < n - 1 then δ ⟨k, h⟩ else 0 := by
      intro i
      rw [prefix_sum_of_diff hdiff hn i, ← Finset.mul_sum]
    have hfirst : σx ⟨0, hn⟩ =
        -(E * ((1 / (n : ℝ)) * ∑ a ∈ Finset.range n,
          ∑ k ∈ Finset.range a, if h : k < n - 1 then δ ⟨k, h⟩ else 0)) := by
      have hsum_pref : (∑ i : Fin n, (σx ⟨0, hn⟩ +
          E * ∑ k ∈ Finset.range i, if h : k < n - 1 then δ ⟨k, h⟩ else 0)) = 0 := by
        calc
          _ = ∑ i : Fin n, σx i := Finset.sum_congr rfl fun i _ ↦ (hpref i).symm
          _ = 0 := hsum
      have hswap : (∑ i : Fin n, ∑ k ∈ Finset.range i,
          if h : k < n - 1 then δ ⟨k, h⟩ else 0) =
          ∑ a ∈ Finset.range n, ∑ k ∈ Finset.range a,
            if h : k < n - 1 then δ ⟨k, h⟩ else 0 :=
        Fin.sum_univ_eq_sum_range (fun a ↦ ∑ k ∈ Finset.range a,
          if h : k < n - 1 then δ ⟨k, h⟩ else 0) n
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, hswap] at hsum_pref
      field_simp [hnR] at hsum_pref ⊢
      linarith
    have hσx : σx = weightlessStressX n E δ := by
      ext i
      rw [hpref i, hfirst, weightlessStressX_apply]
      ring
    refine ⟨hσx, hσy, ?_, ?_⟩
    · intro i
      have h1 := (hconst i).1
      rw [h1, constitutiveEx_apply, hσy, hσx]
      ring
    · intro i
      have h2 := (hconst i).2
      rw [h2, constitutiveEy_apply, hσy, hσx]
      ring
  · rintro ⟨rfl, hσy, hεx, hεy⟩
    refine ⟨?_, ?_, ?_, hσy⟩
    · intro i
      refine ⟨?_, ?_⟩
      · rw [hεx i, constitutiveEx_apply, hσy i]
        ring
      · rw [hεy i, constitutiveEy_apply, hσy i]
        ring
    · intro k hk
      have hk1 : k < n - 1 := Nat.lt_sub_of_add_lt hk
      rw [hεx ⟨k + 1, hk⟩, hεx ⟨k, Nat.lt_of_succ_lt hk⟩,
        weightlessStressX_apply, weightlessStressX_apply]
      simp only [Finset.sum_range_succ, dite_eq_left hk1]
      field_simp [hE]
      ring
    · simp_rw [weightlessStressX_apply, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hswap : (∑ x : Fin n, ∑ k ∈ Finset.range x,
          if hk : k < n - 1 then δ ⟨k, hk⟩ else 0) =
          ∑ a ∈ Finset.range n, ∑ k ∈ Finset.range a,
            if hk : k < n - 1 then δ ⟨k, hk⟩ else 0 :=
        Fin.sum_univ_eq_sum_range (fun a ↦ ∑ k ∈ Finset.range a,
          if hk : k < n - 1 then δ ⟨k, hk⟩ else 0) n
      rw [hswap]
      field_simp [hnR]
      ring

/-- For uniform incompatibility `δ_k = δ₀`, the horizontal stress in a weightless stack is
affine: `σx_i = (i + 1 - (n + 1)/2) * E * δ₀` (`\eqref{4}`). -/
theorem weightless_uniform_incompatibility {n : ℕ} (hn : 0 < n) (E δ₀ : ℝ) (i : Fin n) :
    weightlessStressX n E (fun _ ↦ δ₀) i =
      (((i : ℝ) + 1) - ((n : ℝ) + 1) / 2) * E * δ₀ := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  rw [weightlessStressX_apply]
  have hi : (∑ k ∈ Finset.range i, if hk : k < n - 1 then δ₀ else 0) = (i : ℝ) * δ₀ := by
    have hcongr : ∑ k ∈ Finset.range i, (if hk : k < n - 1 then δ₀ else 0) =
        ∑ _k ∈ Finset.range i, δ₀ := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [dite_eq_left (by omega)]
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have ha : (∑ a ∈ Finset.range n, ∑ k ∈ Finset.range a,
      if hk : k < n - 1 then δ₀ else 0) = (n : ℝ) * ((n : ℝ) - 1) / 2 * δ₀ := by
    have hconst : (∑ a ∈ Finset.range n, ∑ k ∈ Finset.range a,
        if hk : k < n - 1 then δ₀ else 0) =
        (∑ a ∈ Finset.range n, (a : ℝ)) * δ₀ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [Finset.mem_range] at ha
      have hinner : ∑ k ∈ Finset.range a, (if hk : k < n - 1 then δ₀ else 0) =
          ∑ _k ∈ Finset.range a, δ₀ := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        rw [dite_eq_left (by omega)]
      rw [hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsum_id : ∀ m : ℕ, (2 : ℝ) * ∑ a ∈ Finset.range m, (a : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add]
        push_cast
        linarith
    rw [hconst, show ∑ a ∈ Finset.range n, (a : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 by
      linarith [hsum_id n]]
  rw [hi, ha]
  field_simp [hnR]
  ring

/-- For uniform incompatibility `δ₀` with `0 < E * δ₀`, blocks below the midpoint are in
compression and blocks above the midpoint are in tension (Section 2.2). -/
theorem weightless_uniform_sign {n : ℕ} (hn : 0 < n) {E δ₀ : ℝ} (hpos : 0 < E * δ₀)
    (i : Fin n) :
    ((((i : ℝ) + 1) < ((n : ℝ) + 1) / 2) →
      weightlessStressX n E (fun _ ↦ δ₀) i < 0) ∧
    ((((n : ℝ) + 1) / 2 < ((i : ℝ) + 1)) →
      0 < weightlessStressX n E (fun _ ↦ δ₀) i) := by
  rw [weightless_uniform_incompatibility hn E δ₀ i, mul_assoc]
  constructor
  · intro hlt
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hpos
  · intro hgt
    exact mul_pos (sub_pos.mpr hgt) hpos

/-- Singular incompatibility at the middle interface (`k = 9` in 0-based `Fin 19`, corresponding
to interface `10` in a 20-block stack) yields piecewise constant stress `∓ E * δ₀ / 2`
(`\eqref{4new}`). -/
theorem weightless_singular_incompatibility_twenty (E δ₀ : ℝ) (i : Fin 20) :
    weightlessStressX 20 E (fun k : Fin 19 ↦ if (k : ℕ) = 9 then δ₀ else 0) i =
      if (i : ℕ) < 10 then -E * δ₀ / 2 else E * δ₀ / 2 := by
  rw [weightlessStressX_apply]
  have h10 : (∑ a ∈ Finset.range 20, ∑ k ∈ Finset.range a,
      if hk : k < 19 then (if k = 9 then δ₀ else 0) else 0) = 10 * δ₀ := by
    rw [sum_range_sum_range_eq]
    rw [Finset.sum_eq_single 9]
    · norm_num
    · intro k hk hne
      rw [Finset.mem_range] at hk
      simp [hk, hne]
    · intro hmem
      simp at hmem
  have hi_sum : (∑ k ∈ Finset.range i,
      if hk : k < 19 then (if k = 9 then δ₀ else 0) else 0) =
      if (i : ℕ) < 10 then 0 else δ₀ := by
    split_ifs with hlt
    · refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hne : k ≠ 9 := by omega
      simp [hne]
    · have h9 : 9 ∈ Finset.range i := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single 9]
      · simp
      · intro k _ hne
        simp [hne]
      · intro hnot
        exact False.elim (hnot h9)
  rw [h10, hi_sum]
  split_ifs <;> ring

/-- Equilibrium equations for a heavy stack with lumped weights `b : Fin n → ℝ`
(`\eqref{555}`). -/
def IsHeavyEquilibrium (n : ℕ) (b σx σy : Fin n → ℝ) : Prop :=
  (∑ i : Fin n, σx i = 0) ∧
  (∀ (k : ℕ) (hk : k + 1 < n),
    σy ⟨k + 1, hk⟩ - σy ⟨k, Nat.lt_of_succ_lt hk⟩ = b ⟨k, Nat.lt_of_succ_lt hk⟩) ∧
  (∀ hn : 0 < n, σy ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = -b ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)

lemma isHeavyEquilibrium_def (n : ℕ) (b σx σy : Fin n → ℝ) :
    IsHeavyEquilibrium n b σx σy =
      ((∑ i : Fin n, σx i = 0) ∧
       (∀ (k : ℕ) (hk : k + 1 < n),
         σy ⟨k + 1, hk⟩ - σy ⟨k, Nat.lt_of_succ_lt hk⟩ = b ⟨k, Nat.lt_of_succ_lt hk⟩) ∧
       (∀ hn : 0 < n, σy ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ =
         -b ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)) := by
  rw [IsHeavyEquilibrium]

/-- Vertical equilibrium stress `σy_i = -∑_{s ≥ i} b_s` in a heavy stack (`\eqref{6}`). -/
noncomputable def heavyStressY (n : ℕ) (b : Fin n → ℝ) (i : Fin n) : ℝ :=
  -∑ s ∈ Finset.Ico (i : ℕ) n, if hs : s < n then b ⟨s, hs⟩ else 0

@[simp]
lemma heavyStressY_apply (n : ℕ) (b : Fin n → ℝ) (i : Fin n) :
    heavyStressY n b i =
      -∑ s ∈ Finset.Ico (i : ℕ) n, if hs : s < n then b ⟨s, hs⟩ else 0 := by
  rw [heavyStressY]

/-- Vertical equilibrium holds if and only if `σy = heavyStressY n b` (`\eqref{6}`). -/
theorem heavy_vertical_stress_iff (n : ℕ) (b σy : Fin n → ℝ) :
    ((∀ (k : ℕ) (hk : k + 1 < n),
        σy ⟨k + 1, hk⟩ - σy ⟨k, Nat.lt_of_succ_lt hk⟩ = b ⟨k, Nat.lt_of_succ_lt hk⟩) ∧
      (∀ hn : 0 < n, σy ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ =
        -b ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)) ↔
    σy = heavyStressY n b := by
  constructor
  · rintro ⟨hdiff, htop⟩
    ext ⟨m, hm⟩
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le m) hm
    obtain ⟨d, hd⟩ : ∃ d, n - 1 - m = d := ⟨n - 1 - m, rfl⟩
    induction d generalizing m with
    | zero =>
      have hm_eq : m = n - 1 := by omega
      subst hm_eq
      rw [htop hn, heavyStressY_apply]
      have hico : Finset.Ico (n - 1) n = {n - 1} := by
        ext s
        simp only [Finset.mem_Ico, Finset.mem_singleton]
        omega
      rw [hico, Finset.sum_singleton, dite_eq_left (Nat.sub_lt hn Nat.one_pos)]
    | succ d ih =>
      have hk : m + 1 < n := by omega
      have hstep := hdiff m hk
      have hind := ih (m + 1) hk (by omega)
      rw [hind] at hstep
      rw [heavyStressY_apply] at hstep ⊢
      have hico : Finset.Ico m n = insert m (Finset.Ico (m + 1) n) := by
        ext s
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hnotmem : m ∉ Finset.Ico (m + 1) n := by simp
      rw [hico, Finset.sum_insert hnotmem, dite_eq_left hm]
      linarith
  · rintro rfl
    refine ⟨?_, ?_⟩
    · intro k hk
      rw [heavyStressY_apply, heavyStressY_apply]
      have hico : Finset.Ico k n = insert k (Finset.Ico (k + 1) n) := by
        ext s
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hnotmem : k ∉ Finset.Ico (k + 1) n := by simp
      rw [hico, Finset.sum_insert hnotmem, dite_eq_left (Nat.lt_of_succ_lt hk)]
      ring
    · intro hn
      rw [heavyStressY_apply]
      have hico : Finset.Ico (n - 1) n = {n - 1} := by
        ext s
        simp only [Finset.mem_Ico, Finset.mem_singleton]
        omega
      rw [hico, Finset.sum_singleton, dite_eq_left (Nat.sub_lt hn Nat.one_pos)]

/-- Closed-form horizontal stress in a heavy incompatible stack
(`\eqref{778}` / `\eqref{319}`). -/
noncomputable def heavyStressX (n : ℕ) (E ν : ℝ) (δ : Fin (n - 1) → ℝ) (b : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  (∑ k ∈ Finset.range i,
    (E * (if hk : k < n - 1 then δ ⟨k, hk⟩ else 0) +
     ν * (if hkb : k < n then b ⟨k, hkb⟩ else 0))) -
  (1 / (n : ℝ)) * ∑ k ∈ Finset.range (n - 1),
    ((n - 1 - k : ℕ) : ℝ) *
      (E * (if hk : k < n - 1 then δ ⟨k, hk⟩ else 0) +
       ν * (if hkb : k < n then b ⟨k, hkb⟩ else 0))

@[simp]
lemma heavyStressX_apply (n : ℕ) (E ν : ℝ) (δ : Fin (n - 1) → ℝ) (b : Fin n → ℝ) (i : Fin n) :
    heavyStressX n E ν δ b i =
      (∑ k ∈ Finset.range i,
        (E * (if hk : k < n - 1 then δ ⟨k, hk⟩ else 0) +
         ν * (if hkb : k < n then b ⟨k, hkb⟩ else 0))) -
      (1 / (n : ℝ)) * ∑ k ∈ Finset.range (n - 1),
        ((n - 1 - k : ℕ) : ℝ) *
          (E * (if hk : k < n - 1 then δ ⟨k, hk⟩ else 0) +
           ν * (if hkb : k < n then b ⟨k, hkb⟩ else 0)) := by
  rw [heavyStressX]

/-- Closed-form horizontal strain in a heavy incompatible stack
(`\eqref{1}` + `\eqref{778}`). -/
noncomputable def heavyStrainX (n : ℕ) (E ν : ℝ) (δ : Fin (n - 1) → ℝ) (b : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  constitutiveEx E ν (heavyStressX n E ν δ b i) (heavyStressY n b i)

@[simp]
lemma heavyStrainX_apply (n : ℕ) (E ν : ℝ) (δ : Fin (n - 1) → ℝ) (b : Fin n → ℝ) (i : Fin n) :
    heavyStrainX n E ν δ b i =
      constitutiveEx E ν (heavyStressX n E ν δ b i) (heavyStressY n b i) := by
  rw [heavyStrainX]

/-- Closed-form vertical strain in a heavy incompatible stack
(`\eqref{1}` + `\eqref{6}` + `\eqref{778}`). -/
noncomputable def heavyStrainY (n : ℕ) (E ν : ℝ) (δ : Fin (n - 1) → ℝ) (b : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  constitutiveEy E ν (heavyStressX n E ν δ b i) (heavyStressY n b i)

@[simp]
lemma heavyStrainY_apply (n : ℕ) (E ν : ℝ) (δ : Fin (n - 1) → ℝ) (b : Fin n → ℝ) (i : Fin n) :
    heavyStrainY n E ν δ b i =
      constitutiveEy E ν (heavyStressX n E ν δ b i) (heavyStressY n b i) := by
  rw [heavyStrainY]

/-- Adjacent horizontal stress jump `σx_{k+1} - σx_k = E * δ_k + ν * b_k` (`\eqref{314}`). -/
lemma heavy_stress_difference {n : ℕ} {E ν : ℝ} (hE : E ≠ 0) {δ : Fin (n - 1) → ℝ}
    {b σx σy εx εy : Fin n → ℝ} (hconst : IsConstitutive n E ν σx σy εx εy)
    (hcomp : IsCompatible n δ εx) (heq : IsHeavyEquilibrium n b σx σy)
    (k : ℕ) (hk : k + 1 < n) :
    σx ⟨k + 1, hk⟩ - σx ⟨k, Nat.lt_of_succ_lt hk⟩ =
      E * δ ⟨k, Nat.lt_sub_of_add_lt hk⟩ + ν * b ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  have hc := (hconst ⟨k + 1, hk⟩).1
  have hc0 := (hconst ⟨k, Nat.lt_of_succ_lt hk⟩).1
  have hcompat := hcomp k hk
  have hvy := heq.2.1 k hk
  rw [hc, hc0, constitutiveEx_apply, constitutiveEx_apply] at hcompat
  have hdiv : ((σx ⟨k + 1, hk⟩ - σx ⟨k, Nat.lt_of_succ_lt hk⟩) -
      ν * (σy ⟨k + 1, hk⟩ - σy ⟨k, Nat.lt_of_succ_lt hk⟩)) / E =
      δ ⟨k, Nat.lt_sub_of_add_lt hk⟩ := by
    field_simp [hE] at hcompat ⊢
    linarith
  have hmul := (div_eq_iff hE).mp hdiv
  rw [hvy] at hmul
  linarith

/-- Closed-form characterization and uniqueness of the horizontal stress in a heavy incompatible
stack (`\eqref{778}` / `\eqref{319}`). -/
theorem heavy_horizontal_stress_eq {n : ℕ} (hn : 0 < n) {E : ℝ} (hE : E ≠ 0) (ν : ℝ)
    (δ : Fin (n - 1) → ℝ) (b σx σy εx εy : Fin n → ℝ)
    (hconst : IsConstitutive n E ν σx σy εx εy) (hcomp : IsCompatible n δ εx)
    (heq : IsHeavyEquilibrium n b σx σy) :
    σx = heavyStressX n E ν δ b := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hdiff : ∀ (k : ℕ) (hk : k + 1 < n),
      σx ⟨k + 1, hk⟩ - σx ⟨k, Nat.lt_of_succ_lt hk⟩ =
        E * (if h : k < n - 1 then δ ⟨k, h⟩ else 0) +
        ν * (if hb : k < n then b ⟨k, hb⟩ else 0) := by
    intro k hk
    rw [dite_eq_left (Nat.lt_sub_of_add_lt hk), dite_eq_left (Nat.lt_of_succ_lt hk)]
    exact heavy_stress_difference hE hconst hcomp heq k hk
  have hpref : ∀ i : Fin n,
      σx i = σx ⟨0, hn⟩ + ∑ k ∈ Finset.range i,
        (E * (if h : k < n - 1 then δ ⟨k, h⟩ else 0) +
         ν * (if hb : k < n then b ⟨k, hb⟩ else 0)) :=
    fun i ↦ prefix_sum_of_diff hdiff hn i
  have hsum := heq.1
  have hsum_pref : (∑ i : Fin n, (σx ⟨0, hn⟩ + ∑ k ∈ Finset.range i,
      (E * (if h : k < n - 1 then δ ⟨k, h⟩ else 0) +
       ν * (if hb : k < n then b ⟨k, hb⟩ else 0)))) = 0 := by
    calc
      _ = ∑ i : Fin n, σx i := Finset.sum_congr rfl fun i _ ↦ (hpref i).symm
      _ = 0 := hsum
  have hswap : (∑ x : Fin n, ∑ k ∈ Finset.range x,
      (E * (if h : k < n - 1 then δ ⟨k, h⟩ else 0) +
       ν * (if hb : k < n then b ⟨k, hb⟩ else 0))) =
      ∑ a ∈ Finset.range n, ∑ k ∈ Finset.range a,
        (E * (if h : k < n - 1 then δ ⟨k, h⟩ else 0) +
         ν * (if hb : k < n then b ⟨k, hb⟩ else 0)) :=
    Fin.sum_univ_eq_sum_range (fun a ↦ ∑ k ∈ Finset.range a,
      (E * (if h : k < n - 1 then δ ⟨k, h⟩ else 0) +
       ν * (if hb : k < n then b ⟨k, hb⟩ else 0))) n
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    hswap, sum_range_sum_range_eq] at hsum_pref
  have hfirst : σx ⟨0, hn⟩ = -(1 / (n : ℝ)) * ∑ k ∈ Finset.range (n - 1),
      ((n - 1 - k : ℕ) : ℝ) *
        (E * (if h : k < n - 1 then δ ⟨k, h⟩ else 0) +
         ν * (if hb : k < n then b ⟨k, hb⟩ else 0)) := by
    field_simp [hnR] at hsum_pref ⊢
    linarith
  ext i
  rw [hpref i, hfirst, heavyStressX_apply]
  ring

/-- The closed-form heavy horizontal stress and vertical stress satisfy the full system
`\eqref{1}`–`\eqref{eq:1}`–`\eqref{555}` when `E ≠ 0`. -/
theorem heavy_closed_form_solves {n : ℕ} (hn : 0 < n) {E : ℝ} (hE : E ≠ 0) (ν : ℝ)
    (δ : Fin (n - 1) → ℝ) (b : Fin n → ℝ) :
    IsConstitutive n E ν (heavyStressX n E ν δ b) (heavyStressY n b)
      (heavyStrainX n E ν δ b) (heavyStrainY n E ν δ b) ∧
    IsCompatible n δ (heavyStrainX n E ν δ b) ∧
    IsHeavyEquilibrium n b (heavyStressX n E ν δ b) (heavyStressY n b) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hvert := (heavy_vertical_stress_iff n b (heavyStressY n b)).mpr rfl
  refine ⟨fun _ ↦ ⟨rfl, rfl⟩, ?_, ?_, hvert.1, hvert.2⟩
  · intro k hk
    have hk1 : k < n - 1 := Nat.lt_sub_of_add_lt hk
    have hk0 : k < n := Nat.lt_of_succ_lt hk
    rw [heavyStrainX_apply, heavyStrainX_apply, constitutiveEx_apply, constitutiveEx_apply,
      heavyStressX_apply, heavyStressX_apply]
    have hvy := hvert.1 k hk
    have hvy_eq : heavyStressY n b ⟨k + 1, hk⟩ =
        heavyStressY n b ⟨k, Nat.lt_of_succ_lt hk⟩ + b ⟨k, hk0⟩ := by
      linarith
    rw [hvy_eq]
    simp only [Finset.sum_range_succ, dite_eq_left hk1, dite_eq_left hk0]
    field_simp [hE]
    ring
  · simp_rw [heavyStressX_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hswap : (∑ x : Fin n, ∑ k ∈ Finset.range x,
        (E * (if hk : k < n - 1 then δ ⟨k, hk⟩ else 0) +
         ν * (if hkb : k < n then b ⟨k, hkb⟩ else 0))) =
        ∑ a ∈ Finset.range n, ∑ k ∈ Finset.range a,
          (E * (if hk : k < n - 1 then δ ⟨k, hk⟩ else 0) +
           ν * (if hkb : k < n then b ⟨k, hkb⟩ else 0)) :=
      Fin.sum_univ_eq_sum_range (fun a ↦ ∑ k ∈ Finset.range a,
        (E * (if hk : k < n - 1 then δ ⟨k, hk⟩ else 0) +
         ν * (if hkb : k < n then b ⟨k, hkb⟩ else 0))) n
    rw [hswap, sum_range_sum_range_eq]
    field_simp [hnR]
    ring

/-- Full equivalence characterizing the unique solution of the heavy stack equilibrium system
(`\eqref{1}`, `\eqref{eq:1}`, `\eqref{555}`). -/
theorem heavy_equilibrium_iff {n : ℕ} (hn : 0 < n) {E : ℝ} (hE : E ≠ 0) (ν : ℝ)
    (δ : Fin (n - 1) → ℝ) (b σx σy εx εy : Fin n → ℝ) :
    (IsConstitutive n E ν σx σy εx εy ∧
      IsCompatible n δ εx ∧
      IsHeavyEquilibrium n b σx σy) ↔
    (σx = heavyStressX n E ν δ b ∧
      σy = heavyStressY n b ∧
      εx = heavyStrainX n E ν δ b ∧
      εy = heavyStrainY n E ν δ b) := by
  constructor
  · rintro ⟨hconst, hcomp, heq⟩
    have hσx := heavy_horizontal_stress_eq hn hE ν δ b σx σy εx εy hconst hcomp heq
    have hσy := (heavy_vertical_stress_iff n b σy).mp heq.2
    refine ⟨hσx, hσy, ?_, ?_⟩
    · ext i
      rw [(hconst i).1, hσx, hσy, heavyStrainX_apply]
    · ext i
      rw [(hconst i).2, hσx, hσy, heavyStrainY_apply]
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact heavy_closed_form_solves hn hE ν δ b

/-- Linear superposition of incompatibilities and weights in the horizontal stress
(Figure 4, Section 2.3). -/
theorem heavy_superposition (n : ℕ) (E ν : ℝ) (δ : Fin (n - 1) → ℝ) (b : Fin n → ℝ)
    (i : Fin n) :
    heavyStressX n E ν δ b i =
      weightlessStressX n E δ i + heavyStressX n E ν 0 b i := by
  rw [heavyStressX_apply, weightlessStressX_apply, heavyStressX_apply, sum_range_sum_range_eq]
  have h1 : ∑ k ∈ Finset.range i,
      (E * (if hk : k < n - 1 then δ ⟨k, hk⟩ else 0) +
       ν * (if hkb : k < n then b ⟨k, hkb⟩ else 0)) =
      E * (∑ k ∈ Finset.range i, if hk : k < n - 1 then δ ⟨k, hk⟩ else 0) +
      ∑ k ∈ Finset.range i, (E * (if hk : k < n - 1 then (0 : Fin (n - 1) → ℝ) ⟨k, hk⟩ else 0) +
        ν * (if hkb : k < n then b ⟨k, hkb⟩ else 0)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp
  have h2 : ∑ k ∈ Finset.range (n - 1),
      ((n - 1 - k : ℕ) : ℝ) *
        (E * (if hk : k < n - 1 then δ ⟨k, hk⟩ else 0) +
         ν * (if hkb : k < n then b ⟨k, hkb⟩ else 0)) =
      E * (∑ k ∈ Finset.range (n - 1),
        ((n - 1 - k : ℕ) : ℝ) * (if hk : k < n - 1 then δ ⟨k, hk⟩ else 0)) +
      ∑ k ∈ Finset.range (n - 1),
        ((n - 1 - k : ℕ) : ℝ) *
          (E * (if hk : k < n - 1 then (0 : Fin (n - 1) → ℝ) ⟨k, hk⟩ else 0) +
           ν * (if hkb : k < n then b ⟨k, hkb⟩ else 0)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp only [Pi.zero_apply, mul_zero, zero_add, add_zero] <;> ring
  rw [h1, h2]
  ring

/-- The top block's weight `b_{n-1}` has zero effect on the horizontal stresses `heavyStressX`
(Section 2.3). -/
theorem heavy_stress_independent_of_top_weight (n : ℕ) (E ν : ℝ) (δ : Fin (n - 1) → ℝ)
    (b₁ b₂ : Fin n → ℝ) (hagree : ∀ (k : ℕ) (hk : k < n - 1),
      b₁ ⟨k, Nat.lt_of_lt_pred hk⟩ = b₂ ⟨k, Nat.lt_of_lt_pred hk⟩) (i : Fin n) :
    heavyStressX n E ν δ b₁ i = heavyStressX n E ν δ b₂ i := by
  rw [heavyStressX_apply, heavyStressX_apply]
  have hpref : ∑ k ∈ Finset.range i,
      (E * (if hk : k < n - 1 then δ ⟨k, hk⟩ else 0) +
       ν * (if hkb : k < n then b₁ ⟨k, hkb⟩ else 0)) =
      ∑ k ∈ Finset.range i,
      (E * (if hk : k < n - 1 then δ ⟨k, hk⟩ else 0) +
       ν * (if hkb : k < n then b₂ ⟨k, hkb⟩ else 0)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hk1 : k < n - 1 := by omega
    simp only [dite_eq_left (Nat.lt_of_lt_pred hk1), hagree k hk1]
  have htail : ∑ k ∈ Finset.range (n - 1),
      ((n - 1 - k : ℕ) : ℝ) *
        (E * (if hk : k < n - 1 then δ ⟨k, hk⟩ else 0) +
         ν * (if hkb : k < n then b₁ ⟨k, hkb⟩ else 0)) =
      ∑ k ∈ Finset.range (n - 1),
      ((n - 1 - k : ℕ) : ℝ) *
        (E * (if hk : k < n - 1 then δ ⟨k, hk⟩ else 0) +
         ν * (if hkb : k < n then b₂ ⟨k, hkb⟩ else 0)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    simp only [dite_eq_left (Nat.lt_of_lt_pred hk), hagree k hk]
  rw [hpref, htail]

/-- Uniform incompatibility `δ_k = δ₀` and uniform weight `b_k = b₀` yield affine horizontal
stress `\eqref{4bis}` and horizontal strain `\eqref{eq:11}` with telescopic average shift. -/
theorem heavy_uniform_stress_and_strain {n : ℕ} (hn : 0 < n) {E : ℝ} (hE : E ≠ 0) (ν δ₀ b₀ : ℝ)
    (i : Fin n) :
    heavyStressX n E ν (fun _ ↦ δ₀) (fun _ ↦ b₀) i =
      (((i : ℝ) + 1) - ((n : ℝ) + 1) / 2) * (E * δ₀ + ν * b₀) ∧
    heavyStrainX n E ν (fun _ ↦ δ₀) (fun _ ↦ b₀) i =
      (((i : ℝ) + 1) - ((n : ℝ) + 1) / 2) * δ₀ + ν * (((n : ℝ) + 1) / 2) * (b₀ / E) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hstress : heavyStressX n E ν (fun _ ↦ δ₀) (fun _ ↦ b₀) i =
      (((i : ℝ) + 1) - ((n : ℝ) + 1) / 2) * (E * δ₀ + ν * b₀) := by
    have h1 := weightless_uniform_incompatibility hn 1 (E * δ₀ + ν * b₀) i
    rw [weightlessStressX_apply, sum_range_sum_range_eq] at h1
    rw [heavyStressX_apply]
    have hcongr1 : ∑ k ∈ Finset.range i,
        (E * (if hk : k < n - 1 then δ₀ else 0) + ν * (if hkb : k < n then b₀ else 0)) =
        ∑ k ∈ Finset.range i, if hk : k < n - 1 then E * δ₀ + ν * b₀ else 0 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hk1 : k < n - 1 := by omega
      simp [dite_eq_left hk1, dite_eq_left (Nat.lt_of_lt_pred hk1)]
    have hcongr2 : ∑ k ∈ Finset.range (n - 1),
        ((n - 1 - k : ℕ) : ℝ) *
          (E * (if hk : k < n - 1 then δ₀ else 0) + ν * (if hkb : k < n then b₀ else 0)) =
        ∑ k ∈ Finset.range (n - 1),
          ((n - 1 - k : ℕ) : ℝ) * (if hk : k < n - 1 then E * δ₀ + ν * b₀ else 0) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      simp [dite_eq_left hk, dite_eq_left (Nat.lt_of_lt_pred hk)]
    rw [hcongr1, hcongr2]
    linarith
  refine ⟨hstress, ?_⟩
  rw [heavyStrainX_apply, constitutiveEx_apply, hstress, heavyStressY_apply]
  have hico : ∑ s ∈ Finset.Ico (i : ℕ) n, (if hs : s < n then b₀ else 0) =
      ((n - (i : ℕ) : ℕ) : ℝ) * b₀ := by
    have hcongr : ∑ s ∈ Finset.Ico (i : ℕ) n, (if hs : s < n then b₀ else 0) =
        ∑ _s ∈ Finset.Ico (i : ℕ) n, b₀ := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_Ico] at hs
      rw [dite_eq_left hs.2]
    rw [hcongr, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [hico]
  have hcast : ((n - (i : ℕ) : ℕ) : ℝ) = (n : ℝ) - (i : ℝ) :=
    Nat.cast_sub (Nat.le_of_lt i.isLt)
  rw [hcast]
  field_simp [hE]
  ring

/-- Annealing / stress-compensation equivalence (`\eqref{deltai}`): horizontal stresses vanish in
every block of a heavy stack if and only if `δ_k = -(ν / E) * b_k` for every interface `k`. -/
theorem heavy_horizontal_stress_eq_zero_iff (n : ℕ) {E : ℝ} (hE : E ≠ 0) (ν : ℝ)
    (δ : Fin (n - 1) → ℝ) (b : Fin n → ℝ) :
    (∀ i : Fin n, heavyStressX n E ν δ b i = 0) ↔
      ∀ k : Fin (n - 1), δ k = -(ν / E) * b ⟨k, Nat.lt_of_lt_pred k.isLt⟩ := by
  constructor
  · intro hzero k
    have hk : (k : ℕ) + 1 < n := by omega
    have h1 := hzero ⟨(k : ℕ) + 1, hk⟩
    have h0 := hzero ⟨(k : ℕ), Nat.lt_of_succ_lt hk⟩
    rw [heavyStressX_apply] at h1 h0
    simp only [Finset.sum_range_succ, dite_eq_left k.isLt,
      dite_eq_left (Nat.lt_of_lt_pred k.isLt)] at h1 h0
    have hlin : E * δ k + ν * b ⟨(k : ℕ), Nat.lt_of_succ_lt hk⟩ = 0 := by linarith
    field_simp [hE]
    linarith
  · intro hδ i
    rw [heavyStressX_apply]
    have h1 : ∑ k ∈ Finset.range i,
        (E * (if hk : k < n - 1 then δ ⟨k, hk⟩ else 0) +
         ν * (if hkb : k < n then b ⟨k, hkb⟩ else 0)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hk1 : k < n - 1 := by omega
      rw [dite_eq_left hk1, dite_eq_left (Nat.lt_of_lt_pred hk1), hδ ⟨k, hk1⟩]
      field_simp [hE]
      ring
    have h2 : ∑ k ∈ Finset.range (n - 1),
        ((n - 1 - k : ℕ) : ℝ) *
          (E * (if hk : k < n - 1 then δ ⟨k, hk⟩ else 0) +
           ν * (if hkb : k < n then b ⟨k, hkb⟩ else 0)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [dite_eq_left hk, dite_eq_left (Nat.lt_of_lt_pred hk), hδ ⟨k, hk⟩]
      field_simp [hE]
      ring
    rw [h1, h2]
    ring

end

end Papers.arxiv_2309_14001
