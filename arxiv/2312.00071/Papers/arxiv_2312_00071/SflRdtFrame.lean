module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Studying Hopfield models
   via fully lifted random duality theory", arXiv:2312.00071v1,
   https://arxiv.org/abs/2312.00071. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.SpinGlassConformalKPZ.LiftedRandomDuality
public import PaperLib.Probability.SpinGlassConformalKPZ.SphericalParisiSaddle
public import Papers.arxiv_2312_00071.HopfieldModel

/-!
# Connecting Hopfield Models and Stationarized Fully Lifted RDT (Section 2)

This module formalizes Section 2 of Stojnic (*Studying Hopfield models via fully lifted random
duality theory*, `arXiv:2312.00071v1`):
- the bilinearly indexed sfl RDT parameters, Gaussian increments `(b_k, c_k)`, nested Parisi
  functional `ψ_{S,∞}`, random primal `ψ_{rp}`, fully lifted random dual `ψ_{rd}`, shell
  aggregations `sflShellAgg`, and stationarity conditions (`eq:hmsfl2`–`eq:thmsflrdt2eq2`);
- **Theorem 1** (`thm:thmsflrdt1`, `eq:thmsflrdt2eq3`) on general multi-radius `(X₀, Y₀)` shells
  under `CompleteSflRdtFrame`, including both the full-lifting supremum limit (`thm1_sflRdt`) and
  finite-`d` one-sided dual lower bounds (`thm1_sflRdt_finite_d`), plus the constant-norm
  specialization (`thm1_sflRdt_const_shell`);
- **Corollary 1** (`cor:cor1`, `eq:thmsflrdt2eq1a0`–`eq:thmsflrdt2eq3a0`) specializing to `f = 0`
  and unit-norm shells `x₀ = 1, y₀ = 1` (`cor1_unit_norm`, `cor1_unit_norm_finite_d`,
  `moduloM_unit_norm`), together with the direct bridge linking `hopfieldSqGroundEnergyN` to
  `-ψ_{rp} / √n` and unconditional non-vacuity witnesses on singleton unit vectors.

## Main declarations

- `Papers.«arxiv-2312.00071».HasSflRdtAdmissibleParams`,
  `Papers.«arxiv-2312.00071».HasSflRdtAdmissibleCParams`,
  `Papers.«arxiv-2312.00071».CompleteSflRdtFrame`,
  `Papers.«arxiv-2312.00071».ModuloMSflRdtFrame`.
- `Papers.«arxiv-2312.00071».thm1_sflRdt`,
  `Papers.«arxiv-2312.00071».thm1_sflRdt_finite_d`,
  `Papers.«arxiv-2312.00071».thm1_sflRdt_const_shell`.
- `Papers.«arxiv-2312.00071».cor1_dual_eq`,
  `Papers.«arxiv-2312.00071».cor1_unit_norm`,
  `Papers.«arxiv-2312.00071».cor1_unit_norm_finite_d`,
  `Papers.«arxiv-2312.00071».moduloM_unit_norm`,
  `Papers.«arxiv-2312.00071».hopfieldSqGroundEnergyN_eq_neg_primal`,
  `Papers.«arxiv-2312.00071».cor1_singleton_nonvacuity`,
  `Papers.«arxiv-2312.00071».moduloM_singleton_nonvacuity`.

- `hopflrdt.tex` (`arXiv:2312.00071v1`, `\label{sec:randlincons}`):
  `\label{eq:hmsfl1}`–`\label{eq:thmsflrdt2eq3a0}`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators RealInnerProductSpace Topology

namespace Papers.arxiv_2312_00071

/-! ### 1. Bilinearly indexed sfl RDT definitions (`eq:hmsfl2`–`eq:fl5`) -/

/-- Admissible `r = d + 1` sfl RDT vectors `(p, q, c)` (`eq:hmsfl2`). -/
abbrev HasSflRdtAdmissibleParams := ProbabilityTheory.IsSflRdtParams

/-- Admissible outer exponent vector `c` (`c 0 = 1`, `c (d + 1) = 0`, `c k > 0` for `1 ≤ k ≤ d`).
-/
abbrev HasSflRdtAdmissibleCParams := ProbabilityTheory.IsSflRdtCParams

/-- Increment `b_k = √(p_{k-1} - p_k)` (`eq:fl5`). -/
abbrev sflBk := @ProbabilityTheory.sflRdtB

/-- Increment `c_k = √(q_{k-1} - q_k)` (`eq:fl5`). -/
abbrev sflCk := @ProbabilityTheory.sflRdtC

/-- Nested `r`-level Parisi cascade `φ` (`eq:fl4`, `eq:prac2`). -/
abbrev sflPhi := ProbabilityTheory.sflRdtPhi

/-- Core observable `D_{0,S,∞}` (`eq:fl5`). -/
abbrev sflD0 := ProbabilityTheory.sflRdtD0

/-- Scaled sfl RDT log-partition functional `ψ_{S,∞}` (`eq:fl4`). -/
abbrev sflPsiSInf := ProbabilityTheory.sflRdtPsiSInf

/-- Random primal `ψ_{rp}` (`eq:thmsflrdt2eq1`). -/
abbrev sflPsiRp := ProbabilityTheory.sflRdtPrimal

/-- Fully lifted random dual `ψ_{rd}` (`eq:thmsflrdt2eq1`). -/
abbrev sflPsiRd := ProbabilityTheory.sflRdtDual

/-- Shell-radius minimax aggregation `sflRdtShellAgg` (`eq:thmsflrdt2eq3`). -/
abbrev sflShellAgg := ProbabilityTheory.sflRdtShellAgg

/-- Multi-radius shell condition `SflRdtShells`. -/
abbrev HasSflRdtShells := ProbabilityTheory.SflRdtShells

/-- Multi-radius shell boundedness guard `SflRdtShellBdd`. -/
abbrev HasSflRdtShellBdd := ProbabilityTheory.SflRdtShellBdd

/-- Modulo-`m` (`(p, q)`-only) stationarity predicate. -/
abbrev HasSflRdtStationarityPQ := @ProbabilityTheory.IsSflRdtStationaryPQ

/-- Full `(p, q, c)` stationarity predicate (`eq:thmsflrdt2eq2`). -/
abbrev HasSflRdtStationarity := @ProbabilityTheory.IsSflRdtStationary

/-- Stationary full-lifting dual limit predicate `IsSflRdtDualLimit`. -/
abbrev IsSflRdtDualLimit := ProbabilityTheory.IsSflRdtDualLimit

/-- Stationary `(p, q)`-only dual limit predicate `IsSflRdtPQDualLimit`. -/
abbrev IsSflRdtPQDualLimit := ProbabilityTheory.IsSflRdtPQDualLimit

/-- Complete sfl RDT frame hypothesis from Stojnic (2023). -/
abbrev CompleteSflRdtFrame := ProbabilityTheory.SflRdtCompleteHypothesis

/-- Modulo-`m` sfl RDT frame hypothesis from Stojnic (2023). -/
abbrev ModuloMSflRdtFrame := ProbabilityTheory.SflRdtModuloCHypothesis

/-! ### 2. Singleton shell helpers and Theorem 1 (`thm:thmsflrdt1`) -/

lemma hasSflRdtShells_singleton {m : ℕ → ℕ}
    {X : ∀ n, Set (EuclideanSpace ℝ (Fin n))}
    {Y : ∀ n, Set (EuclideanSpace ℝ (Fin (m n)))}
    {f : ∀ n, EuclideanSpace ℝ (Fin n) → ℝ} {x₀ y₀ : ℝ}
    (hshells : ∀ᶠ n in atTop,
      (X n).Nonempty ∧ IsCompact (X n) ∧ (∀ x ∈ X n, ‖x‖ = x₀) ∧
      (Y n).Nonempty ∧ IsCompact (Y n) ∧ (∀ y ∈ Y n, ‖y‖ = y₀) ∧
      ContinuousOn (f n) (X n)) :
    HasSflRdtShells m X Y f {x₀} {y₀} := by
  dsimp only [HasSflRdtShells]
  rw [ProbabilityTheory.sflRdtShells_def]
  filter_upwards [hshells] with n ⟨hX_ne, hX_c, hX_n, hY_ne, hY_c, hY_n, hf⟩
  refine ⟨fun x hx ↦ by rw [Set.mem_singleton_iff]; exact hX_n x hx,
    fun y hy ↦ by rw [Set.mem_singleton_iff]; exact hY_n y hy, hf, ?_, ?_⟩
  · intro x' hx'
    rw [Set.mem_singleton_iff.mp hx']
    have hset : {x ∈ X n | ‖x‖ = x₀} = X n := by
      ext x; simp only [Set.mem_sep_iff, and_iff_left_iff_imp]; exact hX_n x
    simpa only [hset] using And.intro hX_ne hX_c
  · intro y' hy'
    rw [Set.mem_singleton_iff.mp hy']
    have hset : {y ∈ Y n | ‖y‖ = y₀} = Y n := by
      ext y; simp only [Set.mem_sep_iff, and_iff_left_iff_imp]; exact hY_n y
    simpa only [hset] using And.intro hY_ne hY_c

lemma hasSflRdtShellBdd_singleton (x₀ y₀ s : ℝ) (L : ℝ → ℝ → ℝ) :
    HasSflRdtShellBdd {x₀} {y₀} s L := by
  dsimp only [HasSflRdtShellBdd]
  rw [ProbabilityTheory.sflRdtShellBdd_def]
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · split_ifs <;> rw [Set.image_singleton]
    · exact bddBelow_singleton
    · exact bddAbove_singleton
  · rw [Set.image_singleton]
    exact bddBelow_singleton

lemma sflShellAgg_singleton (x₀ y₀ s : ℝ) (L : ℝ → ℝ → ℝ) :
    sflShellAgg {x₀} {y₀} s L = L x₀ y₀ := by
  rw [sflShellAgg, ProbabilityTheory.sflRdtShellAgg_def, Set.image_singleton,
    Set.image_singleton]
  split_ifs <;> simp

/-- **Theorem 1 (Strong sfl random duality, `thm:thmsflrdt1`, `eq:thmsflrdt2eq3`)**:
on multi-radius shells `(X₀, Y₀) ⊆ (0, ∞)` with `m n / n → α > 0`, under the complete sfl RDT
frame `hsfl`, the normalized expected random primal `𝔼_G[ψ_{rp}] / √n` converges to the
shell-indexed minimax aggregate over `x₀ ∈ X₀, y₀ ∈ Y₀` of the full-lifting supremum `sSup_d
Lrd d x₀ y₀`. -/
theorem thm1_sflRdt {m : ℕ → ℕ}
    {X : ∀ n, Set (EuclideanSpace ℝ (Fin n))}
    {Y : ∀ n, Set (EuclideanSpace ℝ (Fin (m n)))}
    {f : ∀ n, EuclideanSpace ℝ (Fin n) → ℝ}
    {X₀ Y₀ : Set ℝ} {s α : ℝ} (hX₀_ne : X₀.Nonempty) (hY₀_ne : Y₀.Nonempty)
    (hX₀_pos : X₀ ⊆ Set.Ioi 0) (hY₀_pos : Y₀ ⊆ Set.Ioi 0)
    (hs : s = 1 ∨ s = -1) (hα : 0 < α)
    (hm : Tendsto (fun n ↦ (m n : ℝ) / n) atTop (𝓝 α))
    (hshells : HasSflRdtShells m X Y f X₀ Y₀)
    (hsfl : CompleteSflRdtFrame m X Y f X₀ Y₀ s α)
    (Lrd : ℕ → ℝ → ℝ → ℝ)
    (hLrd : ∀ d x₀ y₀, x₀ ∈ X₀ → y₀ ∈ Y₀ → IsSflRdtDualLimit d m X Y f x₀ y₀ s (Lrd d x₀ y₀))
    (hLrd_bdd : ∀ x₀ ∈ X₀, ∀ y₀ ∈ Y₀, BddAbove (Set.range fun d ↦ Lrd d x₀ y₀))
    (hshell_bdd : HasSflRdtShellBdd X₀ Y₀ s (fun x₀ y₀ ↦ sSup (Set.range fun d ↦ Lrd d x₀ y₀))) :
    Tendsto (fun n ↦ (∫ G, sflPsiRp (m n) n (f n) (X n) (Y n) s G
        ∂(TauCeti.Probability.stdGaussianMatrix (m n) n)) / √(n : ℝ))
      atTop
      (𝓝 (sflShellAgg X₀ Y₀ s (fun x₀ y₀ ↦ sSup (Set.range fun d ↦ Lrd d x₀ y₀)))) :=
  (hsfl hX₀_ne hY₀_ne hX₀_pos hY₀_pos hs hα hm hshells).1 Lrd hLrd hLrd_bdd hshell_bdd

/-- **Theorem 1 (Finite-`d` one-sided dual lower bound)**: for every lifting depth `d : ℕ`,
any primal limit `L_primal` is lower-bounded by the shell aggregate of stationary depth-`d` dual
limits `sflShellAgg X₀ Y₀ s Lrd_d ≤ L_primal`. -/
theorem thm1_sflRdt_finite_d {m : ℕ → ℕ}
    {X : ∀ n, Set (EuclideanSpace ℝ (Fin n))}
    {Y : ∀ n, Set (EuclideanSpace ℝ (Fin (m n)))}
    {f : ∀ n, EuclideanSpace ℝ (Fin n) → ℝ}
    {X₀ Y₀ : Set ℝ} {s α : ℝ} (hX₀_ne : X₀.Nonempty) (hY₀_ne : Y₀.Nonempty)
    (hX₀_pos : X₀ ⊆ Set.Ioi 0) (hY₀_pos : Y₀ ⊆ Set.Ioi 0)
    (hs : s = 1 ∨ s = -1) (hα : 0 < α)
    (hm : Tendsto (fun n ↦ (m n : ℝ) / n) atTop (𝓝 α))
    (hshells : HasSflRdtShells m X Y f X₀ Y₀)
    (hsfl : CompleteSflRdtFrame m X Y f X₀ Y₀ s α)
    (d : ℕ) (L_primal : ℝ) (Lrd_d : ℝ → ℝ → ℝ)
    (hL_primal : Tendsto (fun n ↦ (∫ G, sflPsiRp (m n) n (f n) (X n) (Y n) s G
        ∂(TauCeti.Probability.stdGaussianMatrix (m n) n)) / √(n : ℝ)) atTop (𝓝 L_primal))
    (hLrd_d : ∀ x₀ ∈ X₀, ∀ y₀ ∈ Y₀, IsSflRdtDualLimit d m X Y f x₀ y₀ s (Lrd_d x₀ y₀))
    (hshell_bdd : HasSflRdtShellBdd X₀ Y₀ s Lrd_d) :
    sflShellAgg X₀ Y₀ s Lrd_d ≤ L_primal :=
  (hsfl hX₀_ne hY₀_ne hX₀_pos hY₀_pos hs hα hm hshells).2 d L_primal Lrd_d hL_primal hLrd_d
    hshell_bdd

/-- Constant-norm `(x₀, y₀)` shell specialization of Theorem 1 (`thm:thmsflrdt1`). -/
theorem thm1_sflRdt_const_shell {m : ℕ → ℕ}
    {X : ∀ n, Set (EuclideanSpace ℝ (Fin n))}
    {Y : ∀ n, Set (EuclideanSpace ℝ (Fin (m n)))}
    {f : ∀ n, EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ y₀ s α : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (hs : s = 1 ∨ s = -1) (hα : 0 < α)
    (hm : Tendsto (fun n ↦ (m n : ℝ) / n) atTop (𝓝 α))
    (hshells : ∀ᶠ n in atTop,
      (X n).Nonempty ∧ IsCompact (X n) ∧ (∀ x ∈ X n, ‖x‖ = x₀) ∧
      (Y n).Nonempty ∧ IsCompact (Y n) ∧ (∀ y ∈ Y n, ‖y‖ = y₀) ∧
      ContinuousOn (f n) (X n))
    (hsfl : CompleteSflRdtFrame m X Y f {x₀} {y₀} s α)
    (Lrd : ℕ → ℝ)
    (hLrd : ∀ d, IsSflRdtDualLimit d m X Y f x₀ y₀ s (Lrd d))
    (hBdd : BddAbove (Set.range Lrd)) :
    Tendsto (fun n ↦ (∫ G, sflPsiRp (m n) n (f n) (X n) (Y n) s G
        ∂(TauCeti.Probability.stdGaussianMatrix (m n) n)) / √(n : ℝ))
      atTop (𝓝 (sSup (Set.range Lrd))) := by
  have htend := thm1_sflRdt (Set.singleton_nonempty x₀) (Set.singleton_nonempty y₀)
    (Set.singleton_subset_iff.mpr hx₀) (Set.singleton_subset_iff.mpr hy₀)
    hs hα hm (hasSflRdtShells_singleton hshells) hsfl (fun d _ _ ↦ Lrd d)
    (fun d x' y' hx' hy' ↦ by
      rw [Set.mem_singleton_iff.mp hx', Set.mem_singleton_iff.mp hy']; exact hLrd d)
    (fun _ _ _ _ ↦ hBdd)
    (hasSflRdtShellBdd_singleton x₀ y₀ s _)
  simpa only [sflShellAgg_singleton] using htend

/-! ### 3. Corollary 1 (`cor:cor1`) and Hopfield ground-state bridge -/

/-- Dual specialization at `f = 0, x₀ = 1, y₀ = 1` (`eq:thmsflrdt2eq1a0`). -/
theorem cor1_dual_eq {d m n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (Y : Set (EuclideanSpace ℝ (Fin m))) (p q c : Fin (d + 2) → ℝ) (s : ℝ) :
    sflPsiRd d m n (fun _ ↦ 0) X Y p q c 1 1 s =
      (1 / 2 : ℝ) *
          (∑ k : Fin (d + 1), (p k.castSucc * q k.castSucc - p k.succ * q k.succ) * c k.succ) -
        sflPsiSInf d m n (fun _ ↦ 0) X Y p q c 1 1 s := by
  change (1 / 2 : ℝ) * 1 ^ 2 * 1 ^ 2 *
      (∑ k : Fin (d + 1), (p k.castSucc * q k.castSucc - p k.succ * q k.succ) * c k.succ) -
    sflPsiSInf d m n (fun _ ↦ 0) X Y p q c 1 1 s = _
  ring

private lemma unit_shells_with_zero {m : ℕ → ℕ}
    {X : ∀ n, Set (EuclideanSpace ℝ (Fin n))}
    {Y : ∀ n, Set (EuclideanSpace ℝ (Fin (m n)))}
    (hshells : ∀ᶠ n in atTop,
      (X n).Nonempty ∧ IsCompact (X n) ∧ (∀ x ∈ X n, ‖x‖ = 1) ∧
      (Y n).Nonempty ∧ IsCompact (Y n) ∧ (∀ y ∈ Y n, ‖y‖ = 1)) :
    ∀ᶠ n in atTop,
      (X n).Nonempty ∧ IsCompact (X n) ∧ (∀ x ∈ X n, ‖x‖ = 1) ∧
      (Y n).Nonempty ∧ IsCompact (Y n) ∧ (∀ y ∈ Y n, ‖y‖ = 1) ∧
      ContinuousOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) (X n) :=
  hshells.mono fun _ hn ↦ ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2,
    continuousOn_const⟩

/-- **Corollary 1 (Unit-norm operational strong sfl RDT, `cor:cor1`, `eq:thmsflrdt2eq3a0`)**:
for unit-norm shells `∀ x ∈ X n, ‖x‖ = 1` and `∀ y ∈ Y n, ‖y‖ = 1` with `f = 0`,
`𝔼_G[ψ_{rp}] / √n → sSup_d Lrd d`. -/
theorem cor1_unit_norm {m : ℕ → ℕ}
    {X : ∀ n, Set (EuclideanSpace ℝ (Fin n))}
    {Y : ∀ n, Set (EuclideanSpace ℝ (Fin (m n)))}
    {s α : ℝ} (hs : s = 1 ∨ s = -1) (hα : 0 < α)
    (hm : Tendsto (fun n ↦ (m n : ℝ) / n) atTop (𝓝 α))
    (hshells : ∀ᶠ n in atTop,
      (X n).Nonempty ∧ IsCompact (X n) ∧ (∀ x ∈ X n, ‖x‖ = 1) ∧
      (Y n).Nonempty ∧ IsCompact (Y n) ∧ (∀ y ∈ Y n, ‖y‖ = 1))
    (hsfl : CompleteSflRdtFrame m X Y (fun _ _ ↦ 0) {1} {1} s α)
    (Lrd : ℕ → ℝ)
    (hLrd : ∀ d, IsSflRdtDualLimit d m X Y (fun _ _ ↦ 0) 1 1 s (Lrd d))
    (hBdd : BddAbove (Set.range Lrd)) :
    Tendsto (fun n ↦ (∫ G, sflPsiRp (m n) n (fun _ ↦ 0) (X n) (Y n) s G
        ∂(TauCeti.Probability.stdGaussianMatrix (m n) n)) / √(n : ℝ))
      atTop (𝓝 (sSup (Set.range Lrd))) :=
  thm1_sflRdt_const_shell zero_lt_one zero_lt_one hs hα hm (unit_shells_with_zero hshells)
    hsfl Lrd hLrd hBdd

/-- **Corollary 1 (Finite-`d` one-sided bound)**: for unit-norm shells `(X n, Y n)` and every
lifting depth `d : ℕ`, any stationary dual limit `Lrd_d` satisfies `Lrd_d ≤ L_primal`. -/
theorem cor1_unit_norm_finite_d {m : ℕ → ℕ}
    {X : ∀ n, Set (EuclideanSpace ℝ (Fin n))}
    {Y : ∀ n, Set (EuclideanSpace ℝ (Fin (m n)))}
    {s α : ℝ} (hs : s = 1 ∨ s = -1) (hα : 0 < α)
    (hm : Tendsto (fun n ↦ (m n : ℝ) / n) atTop (𝓝 α))
    (hshells : ∀ᶠ n in atTop,
      (X n).Nonempty ∧ IsCompact (X n) ∧ (∀ x ∈ X n, ‖x‖ = 1) ∧
      (Y n).Nonempty ∧ IsCompact (Y n) ∧ (∀ y ∈ Y n, ‖y‖ = 1))
    (hsfl : CompleteSflRdtFrame m X Y (fun _ _ ↦ 0) {1} {1} s α)
    (d : ℕ) (L_primal : ℝ)
    (hL_primal : Tendsto (fun n ↦ (∫ G, sflPsiRp (m n) n (fun _ ↦ 0) (X n) (Y n) s G
        ∂(TauCeti.Probability.stdGaussianMatrix (m n) n)) / √(n : ℝ)) atTop (𝓝 L_primal))
    (Lrd_d : ℝ)
    (hLrd_d : IsSflRdtDualLimit d m X Y (fun _ _ ↦ 0) 1 1 s Lrd_d) :
    Lrd_d ≤ L_primal := by
  have hres := thm1_sflRdt_finite_d (Set.singleton_nonempty (1 : ℝ))
    (Set.singleton_nonempty (1 : ℝ)) (Set.singleton_subset_iff.mpr zero_lt_one)
    (Set.singleton_subset_iff.mpr zero_lt_one) hs hα hm
    (hasSflRdtShells_singleton (unit_shells_with_zero hshells))
    hsfl d L_primal (fun _ _ ↦ Lrd_d) hL_primal
    (fun x' hx' y' hy' ↦ by
      rw [Set.mem_singleton_iff.mp hx', Set.mem_singleton_iff.mp hy']; exact hLrd_d)
    (hasSflRdtShellBdd_singleton 1 1 s _)
  simpa only [sflShellAgg_singleton] using hres

/-- **Modulo-`m` unit-norm bound**: under `ModuloMSflRdtFrame`, any unit-norm primal limit
`L_primal` is upper-bounded by the `(d, c)`-supremum of `(p, q)`-stationary dual limits. -/
theorem moduloM_unit_norm {m : ℕ → ℕ}
    {X : ∀ n, Set (EuclideanSpace ℝ (Fin n))}
    {Y : ∀ n, Set (EuclideanSpace ℝ (Fin (m n)))}
    {s α : ℝ} (hs : s = 1 ∨ s = -1) (hα : 0 < α)
    (hm : Tendsto (fun n ↦ (m n : ℝ) / n) atTop (𝓝 α))
    (hshells : ∀ᶠ n in atTop,
      (X n).Nonempty ∧ IsCompact (X n) ∧ (∀ x ∈ X n, ‖x‖ = 1) ∧
      (Y n).Nonempty ∧ IsCompact (Y n) ∧ (∀ y ∈ Y n, ‖y‖ = 1))
    (hsflMod : ModuloMSflRdtFrame m X Y (fun _ _ ↦ 0) {1} {1} s α)
    (L_primal : ℝ)
    (hL_primal : Tendsto (fun n ↦ (∫ G, sflPsiRp (m n) n (fun _ ↦ 0) (X n) (Y n) s G
        ∂(TauCeti.Probability.stdGaussianMatrix (m n) n)) / √(n : ℝ)) atTop (𝓝 L_primal))
    (Lrd : (d : ℕ) → (Fin (d + 2) → ℝ) → ℝ)
    (hLrd : ∀ d c, HasSflRdtAdmissibleCParams d c →
      IsSflRdtPQDualLimit d m X Y (fun _ _ ↦ 0) 1 1 s c (Lrd d c))
    (hBdd : BddAbove {v : ℝ | ∃ (d : ℕ) (c : Fin (d + 2) → ℝ),
      HasSflRdtAdmissibleCParams d c ∧ v = Lrd d c}) :
    L_primal ≤ sSup {v : ℝ | ∃ (d : ℕ) (c : Fin (d + 2) → ℝ),
      HasSflRdtAdmissibleCParams d c ∧ v = Lrd d c} := by
  have hres := hsflMod (Set.singleton_nonempty (1 : ℝ)) (Set.singleton_nonempty (1 : ℝ))
    (Set.singleton_subset_iff.mpr zero_lt_one) (Set.singleton_subset_iff.mpr zero_lt_one)
    hs hα hm (hasSflRdtShells_singleton (unit_shells_with_zero hshells)) L_primal hL_primal
    (fun d c _ _ ↦ Lrd d c)
    (fun d c hc x' hx' y' hy' ↦ by
      rw [Set.mem_singleton_iff.mp hx', Set.mem_singleton_iff.mp hy']; exact hLrd d c hc)
    (fun _ _ _ _ ↦ hBdd)
    (hasSflRdtShellBdd_singleton 1 1 s _)
  simpa only [sflShellAgg_singleton] using hres

/-- **Connecting Hopfield ground-state energy to `sflPsiRp`** (`eq:prac11` and `eq:negprac11`):
for any finite nonempty `X` and `m > 0`, `hopfieldSqGroundEnergyN X s = -(𝔼_G[ψ_{rp}]) / √n`. -/
theorem hopfieldSqGroundEnergyN_eq_neg_primal {m n : ℕ} (hm : 0 < m)
    (X : Finset (EuclideanSpace ℝ (Fin n))) (hX_ne : X.Nonempty) (s : ℝ) :
    hopfieldSqGroundEnergyN (m := m) X hX_ne s =
      -(∫ G : Matrix (Fin m) (Fin n) ℝ,
          sflPsiRp m n (fun _ ↦ 0) (X : Set (EuclideanSpace ℝ (Fin n))) (Metric.sphere 0 1) s G
          ∂(TauCeti.Probability.stdGaussianMatrix m n)) / √(n : ℝ) := by
  have hpt (G : Matrix (Fin m) (Fin n) ℝ) :
      sflPsiRp m n (fun _ ↦ 0) (X : Set (EuclideanSpace ℝ (Fin n))) (Metric.sphere 0 1) s G =
        -(X.sup' hX_ne fun x ↦ s * ‖G.toEuclideanLin x‖) := by
    change -(sSup ((fun x ↦ s * sSup ((fun y ↦ 0 + ⟪y, G.toEuclideanLin x⟫) ''
          Metric.sphere 0 1)) '' (X : Set (EuclideanSpace ℝ (Fin n))))) =
        -(X.sup' hX_ne fun x ↦ s * ‖G.toEuclideanLin x‖)
    congr 1
    have himg : ((fun x ↦ s * sSup ((fun y ↦ 0 + ⟪y, G.toEuclideanLin x⟫) ''
          Metric.sphere 0 1)) '' (X : Set (EuclideanSpace ℝ (Fin n)))) =
        (fun x ↦ s * ‖G.toEuclideanLin x‖) '' (X : Set (EuclideanSpace ℝ (Fin n))) := by
      refine Set.image_congr fun x _ ↦ ?_
      have h0 : (fun y : EuclideanSpace ℝ (Fin m) ↦ 0 + ⟪y, G.toEuclideanLin x⟫) =
          fun y ↦ hopfieldSqHam G x y := by
        ext y
        exact zero_add _
      rw [h0, sSup_hopfieldSqHam_sphere hm G x]
    rw [himg]
    refine le_antisymm (csSup_le (hX_ne.to_set.image _) ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact Finset.le_sup' (fun x' ↦ s * ‖G.toEuclideanLin x'‖) hx
    · obtain ⟨x₀, hx₀, hx₀_eq⟩ := Finset.exists_mem_eq_sup' hX_ne (fun x ↦ s * ‖G.toEuclideanLin x‖)
      rw [hx₀_eq]
      exact le_csSup (X.finite_toSet.image _).bddAbove ⟨x₀, hx₀, rfl⟩
  simp_rw [hpt, integral_neg, neg_neg]
  rfl

/-- **Non-vacuity witness for Corollary 1**: on unit-vector singletons for `s ∈ {1, -1}`,
`CompleteSflRdtFrame` and stationary `IsSflRdtDualLimit d ... 0` hold unconditionally across all
`d : ℕ` under standard Lean axioms. -/
theorem cor1_singleton_nonvacuity {s : ℝ} (hs : s = 1 ∨ s = -1) :
    CompleteSflRdtFrame (fun n ↦ n)
      (fun n ↦ {if h : 0 < n then EuclideanSpace.single ⟨0, h⟩ (1 : ℝ) else 0})
      (fun n ↦ {if h : 0 < n then EuclideanSpace.single ⟨0, h⟩ (1 : ℝ) else 0})
      (fun _ _ ↦ 0) {1} {1} s 1 ∧
    ∀ d : ℕ, IsSflRdtDualLimit d (fun n ↦ n)
      (fun n ↦ {if h : 0 < n then EuclideanSpace.single ⟨0, h⟩ (1 : ℝ) else 0})
      (fun n ↦ {if h : 0 < n then EuclideanSpace.single ⟨0, h⟩ (1 : ℝ) else 0})
      (fun _ _ ↦ 0) 1 1 s 0 :=
  ProbabilityTheory.sflRdtCompleteHypothesis_singleton hs

/-- **Non-vacuity witness for `ModuloMSflRdtFrame`**: on unit-vector singletons for `s ∈ {1, -1}`,
`ModuloMSflRdtFrame` holds unconditionally across all `(d, c)` under standard Lean axioms. -/
theorem moduloM_singleton_nonvacuity {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ModuloMSflRdtFrame (fun n ↦ n)
      (fun n ↦ {if h : 0 < n then EuclideanSpace.single ⟨0, h⟩ (1 : ℝ) else 0})
      (fun n ↦ {if h : 0 < n then EuclideanSpace.single ⟨0, h⟩ (1 : ℝ) else 0})
      (fun _ _ ↦ 0) {1} {1} s 1 :=
  ProbabilityTheory.sflRdtModuloCHypothesis_singleton hs

end Papers.arxiv_2312_00071
