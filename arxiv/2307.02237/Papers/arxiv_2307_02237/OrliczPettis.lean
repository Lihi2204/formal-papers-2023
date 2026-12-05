module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando León-Saavedra, M. del Carmen
   Listán-García, María Pilar Romero de la Rosa, "Classical theorems through convergence
   methods", arXiv:2307.02237, https://arxiv.org/abs/2307.02237. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.WeakSeries.OrliczPettis
public import Mathlib.Analysis.PSeries
public import Papers.arxiv_2307_02237.OrliczPettisMatrix
public import Papers.arxiv_2307_02237.SummabilityBasic
public import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Section 2: Orlicz–Pettis Type Theorems via Linear Summability Methods

Formalization of Section 2 of `arXiv:2307.02237v1` (*Classical theorems
through convergence methods*):

* `IsRSubseriesConvergent` and `IsInducedSubseriesConvergent`: $\mathcal{R}$-subseries
  convergence of a series $\sum_i x_i$ in a real normed space $X$.
* `orliczPettis_regular_method`: unconditional (norm) summability in a real Banach space $X$ is
  equivalent to subseries convergence with respect to the weak method induced by a regular linear
  summability method $\rho$ on $\mathbb{R}$ satisfying `DivergesToAtTopNotMem ρ` (in particular,
  any regular, positive, tail-invariant method,
  `orliczPettis_regular_positive_tailInvariant_method`), together with
  `exists_regular_tailInvariant_not_orliczPettis` showing that regularity and tail
  invariance alone do not preclude assigning finite limits to harmonic partial sums.
* `quadraticDecayMethod` and `isInducedSubseriesConvergent_quadraticDecayMethod_lp_two_single`:
  explicit counterexample on $\ell^2(\mathbb{N}, \mathbb{R})$ via $\rho(x) = \lim_n x_n / (n+1)^2$
  showing that regularity of $\rho$ cannot be omitted.
* `orliczPettis_ideal` and `orliczPettis_statistical`: characterization via proper
  $\mathcal{D}$-admissible ideals and statistical convergence, plus
  `exists_nonregular_nontrivial_ideal_not_orliczPettis`.
* `orliczPettis_matrix`, `orliczPettis_matrix_of_isRegularMethod`, and `orliczPettis_cesaroStat`:
  specializations to regular real matrix summability and Cesàro statistical convergence.

## Source correspondence

* Section 2, Theorem 2.2 (`\label{teormain}`, `main.tex:180-198`): `IsRSubseriesConvergent`,
  `IsInducedSubseriesConvergent`, `orliczPettis_regular_method`,
  `orliczPettis_regular_positive_tailInvariant_method`,
  `exists_regular_tailInvariant_not_orliczPettis`.
* Section 2, Remark 2.3 (`\label{referee}`, `main.tex:205-211`): `quadraticDecayMethod`,
  `not_isRegularMethod_quadraticDecayMethod`,
  `isInducedSubseriesConvergent_quadraticDecayMethod_lp_two_single`, `not_summable_lp_two_single`.
* Section 2, Corollary 2.4 (`main.tex:230-238`): `orliczPettis_ideal`,
  `exists_nonregular_nontrivial_ideal_not_orliczPettis`, `orliczPettis_statistical`.
* Section 2, Corollary 2.5 (`main.tex:240-248`): `orliczPettis_matrix`,
  `orliczPettis_matrix_of_isRegularMethod`.
* Section 2, Corollary 2.6 (`main.tex:251-253`): `divergesToAtTopNotMem_cesaroStatMethod`,
  `orliczPettis_cesaroStat`.

## Formalization Notes

* Theorem 2.2: requires `DivergesToAtTopNotMem ρ` (counterexample:
  `exists_regular_tailInvariant_not_orliczPettis`).
* Corollary 2.4: requires `I.IsDAdmissible` in addition to `I.IsProper` (counterexample:
  `exists_nonregular_nontrivial_ideal_not_orliczPettis`).
* Corollary 2.6: omits the unused matrix variable carried over from Corollary 2.5.
-/

@[expose] public section

open Filter PaperLib Topology
open scoped ENNReal

namespace Papers.arxiv_2307_02237

section OrliczPettisMain

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A series `∑ i, x i` in `X` is *`R`-subseries convergent* if for every subset `M : Set ℕ`, the
sequence of subseries partial sums `N ↦ ∑ i ∈ Finset.range N, M.indicator x i` `R`-converges to
some `xM : X`. -/
def IsRSubseriesConvergent (R : (ℕ → X) →ₗ.[ℝ] X) (x : ℕ → X) : Prop :=
  ∀ M : Set ℕ, ∃ xM : X, RConvergesTo R (fun N : ℕ ↦ ∑ i ∈ Finset.range N, M.indicator x i) xM

theorem isRSubseriesConvergent_def (R : (ℕ → X) →ₗ.[ℝ] X) (x : ℕ → X) :
    IsRSubseriesConvergent R x ↔
      ∀ M : Set ℕ, ∃ xM : X,
        RConvergesTo R (fun N : ℕ ↦ ∑ i ∈ Finset.range N, M.indicator x i) xM :=
  Iff.rfl

/-- Subseries convergence of `∑ i, x i` with respect to the weak summability method on `X` induced
by a real linear summability method `ρ : (ℕ → ℝ) →ₗ.[ℝ] ℝ`. -/
def IsInducedSubseriesConvergent (ρ : (ℕ → ℝ) →ₗ.[ℝ] ℝ) (x : ℕ → X) : Prop :=
  IsRSubseriesConvergent (inducedWeakMethod ρ X) x

theorem isInducedSubseriesConvergent_def (ρ : (ℕ → ℝ) →ₗ.[ℝ] ℝ) (x : ℕ → X) :
    IsInducedSubseriesConvergent ρ x ↔
      ∀ M : Set ℕ, ∃ xM : X,
        RConvergesTo (inducedWeakMethod ρ X)
          (fun N : ℕ ↦ ∑ i ∈ Finset.range N, M.indicator x i) xM :=
  Iff.rfl

/-- A real linear summability method `ρ` is *positive* if every entrywise nonnegative sequence in
`ρ.domain` has nonnegative `ρ`-limit. -/
def IsPositiveRealMethod (ρ : (ℕ → ℝ) →ₗ.[ℝ] ℝ) : Prop :=
  ∀ (s : ℕ → ℝ) (hs : s ∈ ρ.domain), (∀ n : ℕ, 0 ≤ s n) → 0 ≤ ρ ⟨s, hs⟩

/-- Non-summability of sequences diverging to `+∞`: no sequence `s : ℕ → ℝ` with
`Tendsto s atTop atTop` belongs to `ρ.domain`. -/
def DivergesToAtTopNotMem (ρ : (ℕ → ℝ) →ₗ.[ℝ] ℝ) : Prop :=
  ∀ s : ℕ → ℝ, Tendsto s atTop atTop → s ∉ ρ.domain

/-- Every regular, positive, tail-invariant real linear summability method satisfies
`DivergesToAtTopNotMem`. -/
theorem divergesToAtTopNotMem_of_isRegular_isPositive_isTailInvariant
    {ρ : (ℕ → ℝ) →ₗ.[ℝ] ℝ} (hreg : IsRegularMethod ρ) (hpos : IsPositiveRealMethod ρ)
    (htail : IsTailInvariant ρ) :
    DivergesToAtTopNotMem ρ := by
  intro s hs hs_mem
  set L : ℝ := ρ ⟨s, hs_mem⟩
  obtain ⟨n₀, hn₀⟩ := Filter.tendsto_atTop_atTop.mp hs (L + 1)
  obtain ⟨hshift_mem, hshift_eq⟩ := htail s hs_mem n₀
  have hshift_conv : RConvergesTo ρ (fun n ↦ s (n + n₀)) L := ⟨hshift_mem, hshift_eq⟩
  have hconst_conv : RConvergesTo ρ (fun _ : ℕ ↦ L + 1) (L + 1) :=
    hreg (fun _ ↦ L + 1) (L + 1) tendsto_const_nhds
  have hdiff : RConvergesTo ρ ((fun n ↦ s (n + n₀)) - fun _ : ℕ ↦ L + 1) (L - (L + 1)) :=
    hshift_conv.sub hconst_conv
  have hnonneg : ∀ n : ℕ, 0 ≤ ((fun k ↦ s (k + n₀)) - fun _ : ℕ ↦ L + 1) n := fun n ↦ by
    simp only [Pi.sub_apply, sub_nonneg]
    exact hn₀ (n + n₀) (Nat.le_add_left n₀ n)
  have hle := hpos _ hdiff.mem_domain hnonneg
  rw [hdiff.apply_eq] at hle
  linarith

/-- Let `X` be a real Banach space and `ρ` a regular linear summability method on `ℝ` satisfying
`DivergesToAtTopNotMem ρ`. A series `∑ i, x i` in `X` is unconditionally (norm) summable if and
only if it is `R`-subseries convergent for `R = inducedWeakMethod ρ X`. -/
theorem orliczPettis_regular_method [CompleteSpace X]
    {ρ : (ℕ → ℝ) →ₗ.[ℝ] ℝ} (hρ : IsRegularMethod ρ) (hdiv : DivergesToAtTopNotMem ρ)
    (x : ℕ → X) :
    Summable x ↔ IsInducedSubseriesConvergent ρ x := by
  constructor
  · intro hx M
    refine ⟨∑' i : ℕ, M.indicator x i, ?_⟩
    exact isRegularMethod_inducedWeakMethod hρ _ _ (hx.indicator M).hasSum.tendsto_sum_nat
  · intro hsub
    have hwuc : NormedSpace.IsWeaklyUnconditionallyCauchy ℝ x := by
      rw [NormedSpace.isWeaklyUnconditionallyCauchy_iff]
      intro f
      by_contra hnsum
      let M : Set ℕ := {i : ℕ | 0 ≤ f (x i)}
      let N : Set ℕ := {i : ℕ | f (x i) < 0}
      obtain ⟨xM, hxM⟩ := hsub M
      obtain ⟨xN, hxN⟩ := hsub N
      rw [rConvergesTo_inducedWeakMethod_iff] at hxM hxN
      have hMf := hxM f
      have hNf := hxN f
      have hdiff := hMf.sub hNf
      have heq_seq :
          ((fun n ↦ f (∑ i ∈ Finset.range n, M.indicator x i)) -
            fun n ↦ f (∑ i ∈ Finset.range n, N.indicator x i)) =
          fun n ↦ ∑ i ∈ Finset.range n, ‖f (x i)‖ := by
        ext n
        simp only [Pi.sub_apply, map_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : 0 ≤ f (x i)
        · have hiM : i ∈ M := hi
          have hiN : i ∉ N := not_lt.mpr hi
          simp [M, N, hiM, hiN, Real.norm_eq_abs, abs_of_nonneg hi]
        · have hiM : i ∉ M := hi
          have hiN : i ∈ N := lt_of_not_ge hi
          simp [M, N, hiM, hiN, Real.norm_eq_abs, abs_of_neg (lt_of_not_ge hi)]
      rw [heq_seq] at hdiff
      have htend_top : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, ‖f (x i)‖) atTop atTop :=
        not_summable_iff_tendsto_nat_atTop_of_nonneg (fun _ ↦ norm_nonneg _) |>.mp hnsum
      exact hdiv _ htend_top hdiff.mem_domain
    have hwsc : NormedSpace.IsSubseriesWeaklyConvergent ℝ x := by
      rw [NormedSpace.isSubseriesWeaklyConvergent_iff]
      intro M
      obtain ⟨xM, hxM⟩ := hsub M
      rw [rConvergesTo_inducedWeakMethod_iff] at hxM
      refine ⟨xM, fun f ↦ ?_⟩
      have hsum_f : Summable (M.indicator fun k ↦ f (x k)) := by
        refine Summable.of_norm ?_
        refine ((NormedSpace.isWeaklyUnconditionallyCauchy_iff.mp hwuc) f).of_nonneg_of_le
          (fun _ ↦ norm_nonneg _) fun k ↦ ?_
        by_cases hk : k ∈ M <;> simp [hk]
      have hreg_lim : RConvergesTo ρ
          (fun N : ℕ ↦ ∑ n ∈ Finset.range N, M.indicator (fun k ↦ f (x k)) n)
          (∑' n : ℕ, M.indicator (fun k ↦ f (x k)) n) :=
        hρ _ _ hsum_f.hasSum.tendsto_sum_nat
      have hind_lim : RConvergesTo ρ
          (fun N : ℕ ↦ ∑ n ∈ Finset.range N, M.indicator (fun k ↦ f (x k)) n)
          (f xM) := by
        have hfun :
            (fun n : ℕ ↦ f ((fun N ↦ ∑ i ∈ Finset.range N, M.indicator x i) n)) =
              fun N : ℕ ↦ ∑ n ∈ Finset.range N, M.indicator (fun k ↦ f (x k)) n := by
          ext N
          dsimp only
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk : k ∈ M <;> simp [hk]
        rw [← hfun]
        exact hxM f
      rw [← hreg_lim.unique hind_lim]
      exact hsum_f.hasSum.tendsto_sum_nat
    exact hwsc.summable

/-- In a real Banach space `X`, unconditional summability is equivalent to subseries weak
`ρ`-convergence for any regular, positive, tail-invariant real summability method `ρ`. -/
theorem orliczPettis_regular_positive_tailInvariant_method [CompleteSpace X]
    {ρ : (ℕ → ℝ) →ₗ.[ℝ] ℝ} (hreg : IsRegularMethod ρ) (hpos : IsPositiveRealMethod ρ)
    (htail : IsTailInvariant ρ) (x : ℕ → X) :
    Summable x ↔ IsInducedSubseriesConvergent ρ x :=
  orliczPettis_regular_method hreg
    (divergesToAtTopNotMem_of_isRegular_isPositive_isTailInvariant hreg hpos htail) x

/-- There exists a regular, tail-invariant real linear summability method `ρ : (ℕ → ℝ) →ₗ.[ℝ] ℝ`
that assigns finite limits to harmonic partial sums, so the harmonic series `x i = 1 / (i + 1)` in
`ℝ` is subseries `ρ`-convergent yet not summable. -/
theorem exists_regular_tailInvariant_not_orliczPettis :
    ∃ ρ : (ℕ → ℝ) →ₗ.[ℝ] ℝ,
      IsRegularMethod ρ ∧ IsTailInvariant ρ ∧
      ∃ x : ℕ → ℝ, IsInducedSubseriesConvergent ρ x ∧ ¬ Summable x := by
  let D : Submodule ℝ (ℕ → ℝ) :=
    { carrier := {u : ℕ → ℝ | Tendsto (fun n ↦ u (n + 1) - u n) atTop (𝓝 0)}
      zero_mem' := by simp
      add_mem' := fun {u v} hu hv ↦ by
        have h := hu.add hv
        rw [add_zero] at h
        exact h.congr fun n ↦ by simp only [Pi.add_apply]; ring
      smul_mem' := fun c {u} hu ↦ by
        have h := hu.const_mul c
        rw [mul_zero] at h
        exact h.congr fun n ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring }
  let diffMap : D →ₗ[ℝ] D :=
    { toFun := fun w ↦
        ⟨fun n ↦ w.1 (n + 1) - w.1 n, by
          have hw : Tendsto (fun n ↦ w.1 (n + 1) - w.1 n) atTop (𝓝 0) := w.2
          have h1 := (hw.comp (tendsto_add_atTop_nat 1)).sub hw
          rw [sub_self] at h1
          exact h1.congr fun n ↦ rfl⟩
      map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ by simp; ring)
      map_smul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ by simp; ring) }
  let K : Submodule ℝ D := LinearMap.range diffMap
  let S : Submodule ℝ D :=
    { carrier := {u : D | ∃ L : ℝ, Tendsto u.1 atTop (𝓝 L)}
      zero_mem' := ⟨0, tendsto_const_nhds⟩
      add_mem' := fun ⟨_, hu⟩ ⟨_, hv⟩ ↦ ⟨_, hu.add hv⟩
      smul_mem' := fun c _ ⟨_, hu⟩ ↦ ⟨_, hu.const_smul c⟩ }
  have hS_lim : ∀ (u : D) (hu : u ∈ S),
      Tendsto u.1 atTop (𝓝 (Classical.choose (hu : ∃ L : ℝ, Tendsto u.1 atTop (𝓝 L)))) :=
    fun _ hu ↦ Classical.choose_spec hu
  let limS : S →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ Classical.choose u.2
      map_add' := fun u v ↦ tendsto_nhds_unique (hS_lim _ (u + v).2)
        ((hS_lim _ u.2).add (hS_lim _ v.2))
      map_smul' := fun c u ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        exact tendsto_nhds_unique (hS_lim _ (c • u).2) ((hS_lim _ u.2).const_smul c) }
  have hK_le_S : K ≤ S := by
    rintro _ ⟨w, rfl⟩
    exact ⟨0, w.2⟩
  have hK_vanish : ∀ (u : D) (huK : u ∈ K), limS ⟨u, hK_le_S huK⟩ = 0 := by
    intro u huK
    obtain ⟨w, rfl⟩ := huK
    exact tendsto_nhds_unique (hS_lim (diffMap w) (hK_le_S ⟨w, rfl⟩)) w.2
  let qS : Submodule ℝ (D ⧸ K) := S.map K.mkQ
  have hlim_wellDef : ∀ (u₁ u₂ : D) (hu₁ : u₁ ∈ S) (hu₂ : u₂ ∈ S),
      K.mkQ u₁ = K.mkQ u₂ → limS ⟨u₁, hu₁⟩ = limS ⟨u₂, hu₂⟩ := by
    intro u₁ u₂ hu₁ hu₂ hmk
    have hdiff_K : u₁ - u₂ ∈ K := by
      rw [← K.ker_mkQ, LinearMap.mem_ker, map_sub, hmk, sub_self]
    have hsub : (⟨u₁, hu₁⟩ : S) - ⟨u₂, hu₂⟩ = ⟨u₁ - u₂, hK_le_S hdiff_K⟩ := Subtype.ext rfl
    have hzero := hK_vanish (u₁ - u₂) hdiff_K
    rw [← hsub, map_sub limS, sub_eq_zero] at hzero
    exact hzero
  let fqS : qS →ₗ[ℝ] ℝ :=
    { toFun := fun q ↦ limS ⟨Classical.choose q.2, (Classical.choose_spec q.2).1⟩
      map_add' := fun q₁ q₂ ↦ by
        set u₁ : D := Classical.choose q₁.2
        set u₂ : D := Classical.choose q₂.2
        set u₁₂ : D := Classical.choose (q₁ + q₂).2
        have hu₁ : u₁ ∈ S := (Classical.choose_spec q₁.2).1
        have hu₂ : u₂ ∈ S := (Classical.choose_spec q₂.2).1
        have hu₁₂ : u₁₂ ∈ S := (Classical.choose_spec (q₁ + q₂).2).1
        have hmk : K.mkQ u₁₂ = K.mkQ (u₁ + u₂) := by
          rw [map_add, (Classical.choose_spec q₁.2).2, (Classical.choose_spec q₂.2).2,
            (Classical.choose_spec (q₁ + q₂).2).2]
          rfl
        have heq := hlim_wellDef u₁₂ (u₁ + u₂) hu₁₂ (S.add_mem hu₁ hu₂) hmk
        have hadd : (⟨u₁ + u₂, S.add_mem hu₁ hu₂⟩ : S) = ⟨u₁, hu₁⟩ + ⟨u₂, hu₂⟩ := Subtype.ext rfl
        rw [hadd, map_add] at heq
        exact heq
      map_smul' := fun c q ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        set u : D := Classical.choose q.2
        set u_c : D := Classical.choose (c • q).2
        have hu : u ∈ S := (Classical.choose_spec q.2).1
        have hu_c : u_c ∈ S := (Classical.choose_spec (c • q).2).1
        have hmk : K.mkQ u_c = K.mkQ (c • u) := by
          rw [map_smul, (Classical.choose_spec q.2).2, (Classical.choose_spec (c • q).2).2]
          rfl
        have heq := hlim_wellDef u_c (c • u) hu_c (S.smul_mem c hu) hmk
        have hsmul : (⟨c • u, S.smul_mem c hu⟩ : S) = c • ⟨u, hu⟩ := Subtype.ext rfl
        rw [hsmul, map_smul, smul_eq_mul] at heq
        exact heq }
  obtain ⟨gQ, hgQ⟩ := fqS.exists_extend
  let ρ : (ℕ → ℝ) →ₗ.[ℝ] ℝ :=
    { domain := D
      toFun := gQ.comp K.mkQ }
  have hρ_reg : IsRegularMethod ρ := by
    intro u L hu
    have huD : u ∈ D := by
      have hdiff := (hu.comp (tendsto_add_atTop_nat 1)).sub hu
      rw [sub_self] at hdiff
      exact hdiff
    have huS : (⟨u, huD⟩ : D) ∈ S := ⟨L, hu⟩
    have hqS : K.mkQ ⟨u, huD⟩ ∈ qS := ⟨⟨u, huD⟩, huS, rfl⟩
    refine ⟨huD, ?_⟩
    change gQ (K.mkQ ⟨u, huD⟩) = L
    have hext : gQ (K.mkQ ⟨u, huD⟩) = fqS ⟨K.mkQ ⟨u, huD⟩, hqS⟩ := by
      simpa using LinearMap.congr_fun hgQ ⟨K.mkQ ⟨u, huD⟩, hqS⟩
    rw [hext]
    change limS ⟨Classical.choose hqS, (Classical.choose_spec hqS).1⟩ = L
    rw [hlim_wellDef _ ⟨u, huD⟩ (Classical.choose_spec hqS).1 huS (Classical.choose_spec hqS).2]
    exact tendsto_nhds_unique (hS_lim ⟨u, huD⟩ huS) hu
  have hshift1 : ∀ (u : ℕ → ℝ) (hu : u ∈ D),
      (fun n ↦ u (n + 1)) ∈ D ∧
        ρ ⟨fun n ↦ u (n + 1), by
            have h : Tendsto (fun n ↦ u (n + 1) - u n) atTop (𝓝 0) := hu
            exact h.comp (tendsto_add_atTop_nat 1)⟩ = ρ ⟨u, hu⟩ := by
    intro u hu
    have hu1 : (fun n ↦ u (n + 1)) ∈ D := by
      have h : Tendsto (fun n ↦ u (n + 1) - u n) atTop (𝓝 0) := hu
      exact h.comp (tendsto_add_atTop_nat 1)
    refine ⟨hu1, ?_⟩
    have hdiff_K : (⟨fun n ↦ u (n + 1), hu1⟩ : D) - ⟨u, hu⟩ ∈ K := ⟨⟨u, hu⟩, rfl⟩
    have hmk_eq : K.mkQ ⟨fun n ↦ u (n + 1), hu1⟩ = K.mkQ ⟨u, hu⟩ := by
      rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, K.ker_mkQ]
      exact hdiff_K
    change gQ (K.mkQ ⟨fun n ↦ u (n + 1), hu1⟩) = gQ (K.mkQ ⟨u, hu⟩)
    rw [hmk_eq]
  have hρ_tail : IsTailInvariant ρ := by
    intro u hu k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · simpa using hu
      · congr 1
    | succ k ih =>
      obtain ⟨huk, heqk⟩ := ih
      obtain ⟨huk1, heqk1⟩ := hshift1 (fun n ↦ u (n + k)) huk
      have hfun : (fun n ↦ u (n + (k + 1))) = fun n ↦ (fun m ↦ u (m + k)) (n + 1) := by
        ext n; dsimp only; rw [Nat.add_assoc, Nat.add_comm k 1]
      refine ⟨hfun ▸ huk1, ?_⟩
      have hsub_eq :
          (⟨fun n ↦ u (n + (k + 1)), hfun ▸ huk1⟩ : ρ.domain) =
            ⟨fun n ↦ (fun m ↦ u (m + k)) (n + 1), huk1⟩ :=
        Subtype.ext hfun
      rw [hsub_eq, heqk1, heqk]
  have hnot_harm : ¬ Summable (fun i : ℕ ↦ ((i : ℝ) + 1)⁻¹) := by
    intro hsum
    have hsum0 : Summable (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
      rw [← summable_nat_add_iff 1]
      simpa [Nat.cast_add, Nat.cast_one] using hsum
    exact Real.not_summable_natCast_inv hsum0
  refine ⟨ρ, hρ_reg, hρ_tail, fun i : ℕ ↦ ((i : ℝ) + 1)⁻¹, ?_, hnot_harm⟩
  intro M
  let sM : ℕ → ℝ := fun N ↦ ∑ i ∈ Finset.range N, M.indicator (fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹) i
  have hsM_D : sM ∈ D := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hstep : ∀ n : ℕ, sM (n + 1) - sM n = M.indicator (fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹) n := by
      intro n
      simp [sM, Finset.sum_range_succ]
    refine squeeze_zero_norm (fun n ↦ ?_) hinv
    rw [hstep n, Real.norm_eq_abs]
    by_cases hn : n ∈ M
    · simp only [Set.indicator_of_mem hn]
      exact le_of_eq (abs_of_pos (inv_pos.mpr (by positivity)))
    · simp only [Set.indicator_of_notMem hn, abs_zero]
      positivity
  refine ⟨ρ ⟨sM, hsM_D⟩, ?_⟩
  rw [rConvergesTo_inducedWeakMethod_iff]
  intro f
  have hf_eq : (fun n : ℕ ↦ f (sM n)) = (f 1) • sM := by
    ext n
    have h1 : sM n = sM n • (1 : ℝ) := by simp
    conv_lhs => rw [h1]
    rw [map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  have hf_mem : (fun n : ℕ ↦ f (sM n)) ∈ ρ.domain := by
    rw [hf_eq]
    exact D.smul_mem (f 1) hsM_D
  refine ⟨hf_mem, ?_⟩
  have hsub : (⟨fun n : ℕ ↦ f (sM n), hf_mem⟩ : ρ.domain) = (f 1) • ⟨sM, hsM_D⟩ :=
    Subtype.ext hf_eq
  rw [hsub, LinearPMap.map_smul, smul_eq_mul]
  have hlin : f (ρ ⟨sM, hsM_D⟩) = f 1 * ρ ⟨sM, hsM_D⟩ := by
    have h1 : ρ ⟨sM, hsM_D⟩ = (ρ ⟨sM, hsM_D⟩) • (1 : ℝ) := by simp
    conv_lhs => rw [h1]
    rw [map_smul, smul_eq_mul, mul_comm]
  rw [hlin]

end OrliczPettisMain

section Remark23Counterexample

/-- Convergence of `n ↦ x n / (n + 1)^2` to `L` in `ℝ`. -/
def QuadraticDecayConvergesTo (x : ℕ → ℝ) (L : ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ x n / ((n + 1 : ℝ) ^ 2)) atTop (𝓝 L)

theorem QuadraticDecayConvergesTo.unique {x : ℕ → ℝ} {L₁ L₂ : ℝ}
    (h₁ : QuadraticDecayConvergesTo x L₁) (h₂ : QuadraticDecayConvergesTo x L₂) : L₁ = L₂ :=
  tendsto_nhds_unique h₁ h₂

theorem QuadraticDecayConvergesTo.zero : QuadraticDecayConvergesTo 0 0 := by
  simp [QuadraticDecayConvergesTo]

theorem QuadraticDecayConvergesTo.add {x y : ℕ → ℝ} {Lx Ly : ℝ}
    (hx : QuadraticDecayConvergesTo x Lx) (hy : QuadraticDecayConvergesTo y Ly) :
    QuadraticDecayConvergesTo (x + y) (Lx + Ly) := by
  simpa only [QuadraticDecayConvergesTo, Pi.add_apply, add_div] using Tendsto.add hx hy

theorem QuadraticDecayConvergesTo.smul (c : ℝ) {x : ℕ → ℝ} {L : ℝ}
    (hx : QuadraticDecayConvergesTo x L) :
    QuadraticDecayConvergesTo (c • x) (c • L) := by
  simpa only [QuadraticDecayConvergesTo, Pi.smul_apply, smul_eq_mul, mul_div_assoc] using
    Tendsto.const_mul c hx

/-- The non-regular real linear summability method `ρ(x) = lim_{n → ∞} x_n / (n + 1)^2`. -/
noncomputable def quadraticDecayMethod : (ℕ → ℝ) →ₗ.[ℝ] ℝ where
  domain :=
    { carrier := {x : ℕ → ℝ | ∃ L : ℝ, QuadraticDecayConvergesTo x L}
      zero_mem' := ⟨0, QuadraticDecayConvergesTo.zero⟩
      add_mem' := fun ⟨_, hx⟩ ⟨_, hy⟩ ↦ ⟨_, hx.add hy⟩
      smul_mem' := fun c _ ⟨_, hx⟩ ↦ ⟨_, hx.smul c⟩ }
  toFun :=
    { toFun := fun x ↦ Classical.choose x.2
      map_add' := fun x y ↦
        (@Classical.choose_spec _ (fun L ↦ QuadraticDecayConvergesTo (x.1 + y.1) L)
          ⟨_, (Classical.choose_spec x.2).add (Classical.choose_spec y.2)⟩).unique
          ((Classical.choose_spec x.2).add (Classical.choose_spec y.2))
      map_smul' := fun c x ↦
        (@Classical.choose_spec _ (fun L ↦ QuadraticDecayConvergesTo (c • x.1) L)
          ⟨_, (Classical.choose_spec x.2).smul c⟩).unique
          ((Classical.choose_spec x.2).smul c) }

theorem rConvergesTo_quadraticDecayMethod_iff (x : ℕ → ℝ) (L : ℝ) :
    RConvergesTo quadraticDecayMethod x L ↔
      Tendsto (fun n : ℕ ↦ x n / ((n + 1 : ℝ) ^ 2)) atTop (𝓝 L) := by
  refine ⟨fun ⟨hx, heq⟩ ↦ heq ▸ Classical.choose_spec hx, fun h ↦ ⟨⟨L, h⟩, ?_⟩⟩
  exact (Classical.choose_spec (⟨L, h⟩ : x ∈ quadraticDecayMethod.domain)).unique h

/-- Every bounded real sequence `quadraticDecayMethod`-converges to `0`. -/
theorem rConvergesTo_quadraticDecayMethod_zero_of_bdd {x : ℕ → ℝ}
    (hbdd : ∃ C : ℝ, ∀ n : ℕ, |x n| ≤ C) :
    RConvergesTo quadraticDecayMethod x 0 := by
  rw [rConvergesTo_quadraticDecayMethod_iff]
  obtain ⟨C, hC⟩ := hbdd
  have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
    have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_inv_atTop_zero.comp (hnat.atTop_mul_atTop₀ hnat |>.congr fun n ↦ by ring)
  refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using hinv.const_mul (max C 0))
  have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 :=
    sq_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right ((hC n).trans (le_max_left C 0)) (inv_nonneg.mpr hpos.le)

/-- `quadraticDecayMethod` is not regular: the constant sequence `1` converges to `1` in `ℝ`
but `quadraticDecayMethod`-converges to `0`. -/
theorem not_isRegularMethod_quadraticDecayMethod :
    ¬ IsRegularMethod quadraticDecayMethod := by
  intro hreg
  have h1 := hreg (fun _ ↦ (1 : ℝ)) 1 tendsto_const_nhds
  have h0 : RConvergesTo quadraticDecayMethod (fun _ ↦ (1 : ℝ)) 0 :=
    rConvergesTo_quadraticDecayMethod_zero_of_bdd ⟨1, fun _ ↦ by norm_num⟩
  linarith [h1.unique h0]

/-- On `ℓ²(ℕ, ℝ)`, the canonical basis `(e_i)` is subseries convergent with respect to the weak
method induced by `quadraticDecayMethod` (with every subseries summing to `0`), even though
`∑ i, e_i` is not norm summable (`not_summable_lp_two_single`). -/
theorem isInducedSubseriesConvergent_quadraticDecayMethod_lp_two_single :
    IsInducedSubseriesConvergent quadraticDecayMethod
      (fun i : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (1 : ℝ)) := by
  intro M
  refine ⟨0, ?_⟩
  rw [rConvergesTo_inducedWeakMethod_iff]
  intro f
  rw [map_zero, rConvergesTo_quadraticDecayMethod_iff]
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n + 1 : ℝ) ^ 2))) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine squeeze_zero (fun n ↦ div_nonneg (Nat.cast_nonneg n) (sq_nonneg _)) (fun n ↦ ?_) hlim
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [div_le_iff₀ (sq_pos_of_pos hpos), inv_mul_eq_div, le_div_iff₀ hpos]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  refine squeeze_zero_norm (fun N ↦ ?_) (by simpa using hinv.const_mul ‖f‖)
  dsimp only
  have hpos : (0 : ℝ) < ((N : ℝ) + 1) ^ 2 :=
    sq_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) N])
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
  have hnorm_sum : ‖∑ i ∈ Finset.range N,
      M.indicator (fun i : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (1 : ℝ)) i‖ ≤ (N : ℝ) := by
    calc ‖∑ i ∈ Finset.range N,
          M.indicator (fun i : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (1 : ℝ)) i‖
        ≤ ∑ i ∈ Finset.range N,
          ‖M.indicator (fun i : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (1 : ℝ)) i‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range N, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          by_cases hi : i ∈ M
          · simp [hi, lp.norm_single]
          · simp [hi]
      _ = (N : ℝ) := by simp
  have hf_le : |f (∑ i ∈ Finset.range N,
      M.indicator (fun i : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (1 : ℝ)) i)| ≤
      ‖f‖ * (N : ℝ) :=
    (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left hnorm_sum (norm_nonneg f))
  calc |f (∑ i ∈ Finset.range N,
        M.indicator (fun i : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (1 : ℝ)) i)| /
        ((N + 1 : ℝ) ^ 2)
      ≤ (‖f‖ * (N : ℝ)) / ((N + 1 : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right hf_le hpos.le
    _ = ‖f‖ * ((N : ℝ) / ((N + 1 : ℝ) ^ 2)) := mul_div_assoc _ _ _

/-- The canonical unit vector basis of `ℓ²(ℕ, ℝ)` is not norm summable. -/
theorem not_summable_lp_two_single :
    ¬ Summable (fun i : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (1 : ℝ)) := by
  intro hsum
  have h0 : Tendsto (fun i : ℕ ↦ ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (1 : ℝ)‖) atTop (𝓝 0) := by
    simpa using hsum.tendsto_atTop_zero.norm
  have h1 : (fun i : ℕ ↦ ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (1 : ℝ)‖) = fun _ ↦ (1 : ℝ) := by
    ext i; simp [lp.norm_single]
  rw [h1] at h0
  linarith [tendsto_nhds_unique h0 tendsto_const_nhds]

end Remark23Counterexample

section CorollariesIdealStatMatrixCesaro

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Every proper `D`-admissible ideal `I` on `ℕ` rejects sequences diverging to `+∞`. -/
theorem divergesToAtTopNotMem_idealMethod (I : Order.Ideal (Set ℕ))
    (hI : I.IsProper) (hId : I.IsDAdmissible) :
    DivergesToAtTopNotMem (idealMethod I hI ℝ) := by
  intro s hs ⟨L, hL⟩
  rw [Order.Ideal.tendsto_toFilter_iff_dist] at hL
  have hmem := hL 1 zero_lt_one
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hs (L + 1)
  have hsub : {n : ℕ | N ≤ n} ⊆ {n : ℕ | 1 ≤ dist (s n) L} := fun n hn ↦ by
    simp only [Set.mem_ofPred_eq, Real.dist_eq] at hn ⊢
    linarith [hN n hn, le_abs_self (s n - L)]
  have hcofin : {n : ℕ | N ≤ n} ∈ I := I.lower hsub hmem
  have hfin : (Finset.range N : Set ℕ) ∈ I := by
    rw [Finset.coe_range]
    exact (Order.Ideal.isDAdmissible_iff_Iio_mem.mp hId) N
  have huniv_eq : (↑(Finset.range N) : Set ℕ) ∪ {n : ℕ | N ≤ n} = Set.univ := by
    ext n
    simp only [Finset.coe_range, Set.mem_union, Set.mem_Iio, Set.mem_ofPred_eq, Set.mem_univ,
      iff_true]
    exact lt_or_ge n N
  have huniv : (⊤ : Set ℕ) ∈ I := by
    rw [Set.top_eq_univ, ← huniv_eq]
    exact I.sup_mem hfin hcofin
  exact hI.top_notMem huniv

/-- Let `I` be a proper `D`-admissible ideal on `ℕ` and `X` a real Banach space. A series
`∑ i, x i` in `X` is unconditionally summable iff it is subseries weakly `I`-convergent. -/
theorem orliczPettis_ideal [CompleteSpace X] (I : Order.Ideal (Set ℕ))
    (hI : I.IsProper) (hId : I.IsDAdmissible) (x : ℕ → X) :
    Summable x ↔ IsInducedSubseriesConvergent (idealMethod I hI ℝ) x :=
  orliczPettis_regular_method (isRegularMethod_idealMethod hI hId)
    (divergesToAtTopNotMem_idealMethod I hI hId) x

/-- There exists a proper (nontrivial) non-admissible ideal `I₀` on `ℕ` (`I₀ = {A | 0 ∉ A}`) for
which the canonical basis of `ℓ²(ℕ, ℝ)` is subseries weakly `I₀`-convergent without being
summable. -/
theorem exists_nonregular_nontrivial_ideal_not_orliczPettis :
    ∃ (I₀ : Order.Ideal (Set ℕ)) (hI₀ : I₀.IsProper),
      ¬ I₀.IsDAdmissible ∧
      ∃ x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2,
        IsInducedSubseriesConvergent (idealMethod I₀ hI₀ ℝ) x ∧ ¬ Summable x := by
  let I₀ : Order.Ideal (Set ℕ) :=
    { carrier := {A : Set ℕ | 0 ∉ A}
      lower' := fun {A B} hAB hB h0 ↦ hB (hAB h0)
      nonempty' := ⟨∅, Set.notMem_empty 0⟩
      directed' := fun A hA B hB ↦
        ⟨A ∪ B, fun h ↦ h.elim hA hB, Set.subset_union_left, Set.subset_union_right⟩ }
  have hprop : I₀.IsProper := Order.Ideal.isProper_iff_top_notMem.mpr fun h ↦ h (Set.mem_univ 0)
  refine ⟨I₀, hprop, ?_, fun i : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (1 : ℝ), ?_,
    not_summable_lp_two_single⟩
  · intro hadm
    have h1 : Set.Iio 1 ∈ I₀ := (Order.Ideal.isDAdmissible_iff_Iio_mem.mp hadm) 1
    exact h1 Nat.zero_lt_one
  · intro M
    refine ⟨0, ?_⟩
    rw [rConvergesTo_inducedWeakMethod_iff]
    intro f
    rw [map_zero, rConvergesTo_idealMethod_iff hprop, Order.Ideal.tendsto_toFilter_iff_dist]
    intro ε hε
    change 0 ∉ {n : ℕ | ε ≤ dist (f (∑ i ∈ Finset.range n, M.indicator
      (fun k : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (1 : ℝ)) i)) 0}
    simp [hε.not_ge]

/-- In a real Banach space `X`, unconditional summability is equivalent to subseries weak
statistical convergence (`Order.Ideal.statisticalIdeal`). -/
theorem orliczPettis_statistical [CompleteSpace X] (x : ℕ → X) :
    Summable x ↔ IsInducedSubseriesConvergent (statisticalMethod ℝ) x :=
  orliczPettis_ideal Order.Ideal.statisticalIdeal Order.Ideal.instIsProperStatisticalIdeal
    (Order.Ideal.isDAdmissible_iff_Iio_mem.mpr fun N ↦
      Order.Ideal.fin_le_statisticalIdeal (Order.Ideal.mem_fin_iff.mpr (Set.finite_lt_nat N))) x

/-- Let `A : ℕ → ℕ → ℝ` be a regular real matrix and `X` a real Banach space. A series `∑ i, x i`
in `X` is unconditionally summable if and only if it is subseries weakly `A`-convergent. -/
theorem orliczPettis_matrix [CompleteSpace X] {A : ℕ → ℕ → ℝ} (hA : IsRegularRealMatrix A)
    (x : ℕ → X) :
    Summable x ↔ IsInducedSubseriesConvergent (matrixMethod A ℝ) x := by
  constructor
  · intro hx M
    refine ⟨∑' i : ℕ, M.indicator x i, ?_⟩
    exact isRegularMethod_inducedWeakMethod (isRegularMethod_matrixMethod_real hA) _ _
      (hx.indicator M).hasSum.tendsto_sum_nat
  · intro hsub
    have hwuc : NormedSpace.IsWeaklyUnconditionallyCauchy ℝ x := by
      rw [NormedSpace.isWeaklyUnconditionallyCauchy_iff]
      intro f
      by_contra hnsum
      obtain ⟨M, hM_not⟩ :=
        exists_subset_not_matrixConvergent_of_not_summable_nonneg hA (fun _ ↦ norm_nonneg _) hnsum
      let M₁ : Set ℕ := M ∩ {k : ℕ | 0 ≤ f (x k)}
      let M₂ : Set ℕ := M ∩ {k : ℕ | f (x k) < 0}
      obtain ⟨x₁, hx₁⟩ := hsub M₁
      obtain ⟨x₂, hx₂⟩ := hsub M₂
      rw [rConvergesTo_inducedWeakMethod_iff] at hx₁ hx₂
      have hdiff := (hx₁ f).sub (hx₂ f)
      have heq_seq :
          ((fun N ↦ f (∑ k ∈ Finset.range N, M₁.indicator x k)) -
            fun N ↦ f (∑ k ∈ Finset.range N, M₂.indicator x k)) =
          fun N ↦ ∑ k ∈ Finset.range N, M.indicator (fun i ↦ ‖f (x i)‖) k := by
        ext N
        simp only [Pi.sub_apply, map_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hkM : k ∈ M
        · by_cases hk0 : 0 ≤ f (x k)
          · have h1 : k ∈ M₁ := ⟨hkM, hk0⟩
            have h2 : k ∉ M₂ := fun h ↦ not_lt.mpr hk0 h.2
            simp [hkM, h1, h2, Real.norm_eq_abs, abs_of_nonneg hk0]
          · have h1 : k ∉ M₁ := fun h ↦ hk0 h.2
            have h2 : k ∈ M₂ := ⟨hkM, lt_of_not_ge hk0⟩
            simp [hkM, h1, h2, Real.norm_eq_abs, abs_of_neg (lt_of_not_ge hk0)]
        · have h1 : k ∉ M₁ := fun h ↦ hkM h.1
          have h2 : k ∉ M₂ := fun h ↦ hkM h.1
          simp [hkM, h1, h2]
      rw [heq_seq, rConvergesTo_matrixMethod_iff] at hdiff
      exact hM_not ⟨f x₁ - f x₂, hdiff⟩
    have hwsc : NormedSpace.IsSubseriesWeaklyConvergent ℝ x := by
      rw [NormedSpace.isSubseriesWeaklyConvergent_iff]
      intro M
      obtain ⟨xM, hxM⟩ := hsub M
      rw [rConvergesTo_inducedWeakMethod_iff] at hxM
      refine ⟨xM, fun f ↦ ?_⟩
      have hsum_f : Summable (M.indicator fun k ↦ f (x k)) := by
        refine Summable.of_norm ?_
        refine ((NormedSpace.isWeaklyUnconditionallyCauchy_iff.mp hwuc) f).of_nonneg_of_le
          (fun _ ↦ norm_nonneg _) fun k ↦ ?_
        by_cases hk : k ∈ M <;> simp [hk]
      have hreg_lim : RConvergesTo (matrixMethod A ℝ)
          (fun N : ℕ ↦ ∑ n ∈ Finset.range N, M.indicator (fun k ↦ f (x k)) n)
          (∑' n : ℕ, M.indicator (fun k ↦ f (x k)) n) :=
        isRegularMethod_matrixMethod_real hA _ _ hsum_f.hasSum.tendsto_sum_nat
      have hind_lim : RConvergesTo (matrixMethod A ℝ)
          (fun N : ℕ ↦ ∑ n ∈ Finset.range N, M.indicator (fun k ↦ f (x k)) n)
          (f xM) := by
        have hfun :
            (fun n : ℕ ↦ f ((fun N ↦ ∑ i ∈ Finset.range N, M.indicator x i) n)) =
              fun N : ℕ ↦ ∑ n ∈ Finset.range N, M.indicator (fun k ↦ f (x k)) n := by
          ext N
          dsimp only
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk : k ∈ M <;> simp [hk]
        rw [← hfun]
        exact hxM f
      rw [← hreg_lim.unique hind_lim]
      exact hsum_f.hasSum.tendsto_sum_nat
    exact hwsc.summable

/-- Ordered-partial-sum regularity form of the matrix Orlicz–Pettis equivalence: if
`matrixMethod A ℝ` is a regular linear summability method, then unconditional summability in any
real Banach space `X` is equivalent to subseries weak `A`-convergence. -/
theorem orliczPettis_matrix_of_isRegularMethod [CompleteSpace X] {A : ℕ → ℕ → ℝ}
    (hA : IsRegularMethod (matrixMethod A ℝ)) (x : ℕ → X) :
    Summable x ↔ IsInducedSubseriesConvergent (matrixMethod A ℝ) x :=
  orliczPettis_matrix ((isRegularRealMatrix_iff_isRegularMethod A).mpr hA) x

/-- Cesàro statistical convergence rejects real sequences diverging to `+∞`. -/
theorem divergesToAtTopNotMem_cesaroStatMethod :
    DivergesToAtTopNotMem (cesaroStatMethod ℝ) := by
  intro s hs ⟨L, hL⟩
  rw [isCesaroStatConvergentTo_def] at hL
  have hces_top : Tendsto (cesaroMean s) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop] at hs ⊢
    intro B
    obtain ⟨N₀, hN₀⟩ := hs (B + 1)
    let C₀ : ℝ := ∑ k ∈ Finset.range N₀, s k
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (|C₀| + (N₀ : ℝ) * (|B + 1| + 1))
    refine ⟨N₀ + M₀ + 1, fun n hn ↦ ?_⟩
    have hn_ge : N₀ ≤ n + 1 := by omega
    have hsplit :
        ∑ k ∈ Finset.range (n + 1), s k =
          C₀ + ∑ k ∈ Finset.Ico N₀ (n + 1), s k :=
      (Finset.sum_range_add_sum_Ico s hn_ge).symm
    have htail_ge : ((n + 1 - N₀ : ℕ) : ℝ) * (B + 1) ≤ ∑ k ∈ Finset.Ico N₀ (n + 1), s k := by
      have h1 :
          ∑ _k ∈ Finset.Ico N₀ (n + 1), (B + 1) ≤ ∑ k ∈ Finset.Ico N₀ (n + 1), s k :=
        Finset.sum_le_sum fun k hk ↦ hN₀ k (Finset.mem_Ico.mp hk).1
      rwa [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h1
    have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [cesaroMean_def, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ hpos_n, hsplit]
    have hcast : ((n + 1 - N₀ : ℕ) : ℝ) = ((n : ℝ) + 1) - (N₀ : ℝ) := by
      rw [Nat.cast_sub hn_ge, Nat.cast_add, Nat.cast_one]
    rw [hcast] at htail_ge
    have hC0 : -|C₀| ≤ C₀ := neg_abs_le C₀
    have hB1 : B + 1 ≤ |B + 1| := le_abs_self (B + 1)
    have hN0_nonneg : (0 : ℝ) ≤ (N₀ : ℝ) := Nat.cast_nonneg N₀
    have hM0_lt : |C₀| + (N₀ : ℝ) * (|B + 1| + 1) < (n : ℝ) + 1 := by
      have : (M₀ : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : M₀ ≤ n + 1)
      linarith
    nlinarith
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hces_top (L + 1)
  have hsub : {n : ℕ | N ≤ n} ⊆ {n : ℕ | 1 ≤ dist (cesaroMean s n) L} := fun n hn ↦ by
    simp only [Set.mem_ofPred_eq, Real.dist_eq] at hn ⊢
    linarith [hN n hn, le_abs_self (cesaroMean s n - L)]
  rw [Filter.isStatisticallyConvergentTo_iff_mem_statisticalIdeal] at hL
  have hcofin : {n : ℕ | N ≤ n} ∈ Order.Ideal.statisticalIdeal :=
    Order.Ideal.statisticalIdeal.lower hsub (hL 1 zero_lt_one)
  have hId_stat : Order.Ideal.statisticalIdeal.IsDAdmissible :=
    Order.Ideal.isDAdmissible_iff_Iio_mem.mpr fun M ↦
      Order.Ideal.fin_le_statisticalIdeal (Order.Ideal.mem_fin_iff.mpr (Set.finite_lt_nat M))
  have hfin : (Finset.range N : Set ℕ) ∈ Order.Ideal.statisticalIdeal := by
    rw [Finset.coe_range]
    exact (Order.Ideal.isDAdmissible_iff_Iio_mem.mp hId_stat) N
  have huniv_eq : (↑(Finset.range N) : Set ℕ) ∪ {n : ℕ | N ≤ n} = Set.univ := by
    ext n
    simp only [Finset.coe_range, Set.mem_union, Set.mem_Iio, Set.mem_ofPred_eq, Set.mem_univ,
      iff_true]
    exact lt_or_ge n N
  have huniv : (⊤ : Set ℕ) ∈ Order.Ideal.statisticalIdeal := by
    rw [Set.top_eq_univ, ← huniv_eq]
    exact Order.Ideal.statisticalIdeal.sup_mem hfin hcofin
  exact Order.Ideal.instIsProperStatisticalIdeal.top_notMem huniv

/-- Let `X` be a real Banach space. A series `∑ i, x i` in `X` is unconditionally summable if and
only if it is subseries weakly Cesàro statistically convergent. -/
theorem orliczPettis_cesaroStat [CompleteSpace X] (x : ℕ → X) :
    Summable x ↔ IsInducedSubseriesConvergent (cesaroStatMethod ℝ) x :=
  orliczPettis_regular_method isRegularMethod_cesaroStatMethod
    divergesToAtTopNotMem_cesaroStatMethod x

end CorollariesIdealStatMatrixCesaro

end Papers.arxiv_2307_02237
