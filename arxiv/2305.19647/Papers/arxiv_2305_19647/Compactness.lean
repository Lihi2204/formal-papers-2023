module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Sabor Behmanush, M. Kucukaslan, "Some
   properties of I*-sequential topological space", arXiv:2305.19647,
   https://arxiv.org/abs/2305.19647. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19647.Topology
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.Defs.Sequences

import Mathlib.Topology.Sequences

/-!
# Sequentially $\mathcal{I}^*$-Compact Subsets, $\mathcal{I}^*$-Boundedness, and Subsequences

This module formalizes Section 3 (`main.tex:447-544`) of H. Sabor Behmanush and M. Kucukaslan,
*Some properties of $\mathcal{I}^*$-sequential topological space* (`arXiv:2305.19647`), including
the topological characterization of $\mathcal{I}^*$-separation and $\mathcal{I}^*$-compactness,
the equivalence of sequential $\mathcal{I}^*$-compactness with sequential compactness,
comparison between $\mathcal{I}$- and $\mathcal{I}^*$-compactness (Theorem 13), $\mathcal{I}^*$-
boundedness in normed spaces (Theorem 14 and Corollary 3), boundedness of continuous real images of
sequentially $\mathcal{I}^*$-compact subsets (Theorem 15), product and continuous-image preservation
of sequential $\mathcal{I}^*$-compactness (Lemma 1 and Theorem 16), order-reversal of
$\tau_{\mathcal{I}^*}$ in the ideal $\mathcal{I}$ (Theorem 17 and Corollary 4), subsequence
convergence criteria and counterexamples (Theorem 18 and Example 4), and intended-domain
non-vacuity checks.

## Main declarations

- `isIStarSeparated_iff_t2Space`, `isIStarCompact_iff_isCompact`,
  `isSeqIStarCompact_iff_isSeqCompact`: bridges between $\mathcal{I}^*$-separation /
  $\mathcal{I}^*$-compactness and Mathlib's `T2Space` / `IsCompact` on `iStarTopology I`, plus
  equivalence of sequential $\mathcal{I}^*$-compactness with `IsSeqCompact`.
- `IsIStarCompact.isICompact`, `IsICompact.isCompact`, `isIStarCompact_cofinal_iff_isICompact`,
  `isIStarCompact_iff_isICompact_of_noAccPt`, `isIStarCompact_iff_isICompact_of_sequentialSpace`,
  `exists_isDAdmissible_isICompact_not_isIStarCompact`,
  `exists_isProper_isIStarCompact_not_isICompact`, `exists_isIStarOpen_not_isIOpen`: every
  $\mathcal{I}^*$-compact set is $\mathcal{I}$-compact for admissible ideals, every
  $\mathcal{I}$-compact set is compact for proper ideals, equivalences for $\mathcal{I}_{Fin}$,
  spaces without limit points, and sequential spaces, direct counterexample to Theorem 13 as stated
  without properness (`main.tex:467-472`), sharpness counterexample without admissibility, and
  counterexample for admissible proper ideals to the cover-inclusion step
  ($\tau_{\mathcal{I}^*} \subseteq \tau_{\mathcal{I}}$) used in `main.tex:470`.
- `IsIBounded.isIStarBounded`, `isIBounded_of_isBounded_range`,
  `isIStarBounded_of_isBounded_range`: $\mathcal{I}$-bounded and norm-bounded sequences are
  $\mathcal{I}^*$-bounded (Theorem 14 and Corollary 3).
- `isBounded_image_of_isSeqIStarContinuous`, `isIStarBounded_of_mem_image`: real-valued
  sequentially $\mathcal{I}^*$-continuous images of sequentially $\mathcal{I}^*$-compact sets are
  bounded and every sequence therein is $\mathcal{I}^*$-bounded (Theorem 15).
- `IsSeqIStarCompact.prod`, `isSeqIStarCompact_prod_iff`,
  `exists_isSeqIStarCompact_prod_not_isSeqIStarCompact`, `IsSeqIStarCompact.image`,
  `IsSeqIStarCompact.range`: preservation of sequential $\mathcal{I}^*$-compactness under
  products (with counterexample when a factor is empty) and sequentially
  $\mathcal{I}^*$-continuous maps (Lemma 1 and Theorem 16).
- `IsIStarOpen.anti`, `iStarTopology_eq`, `iStarTopology_le_of_le`: invariance of
  $\tau_{\mathcal{I}^*}$ across ideals on $\mathbb{N}$ and order comparison
  $\tau_{\mathcal{I}^*} \le \tau_{\mathcal{J}^*}$ for $\mathcal{I} \le \mathcal{J}$ (Theorem 17
  and Corollary 4).
- `iStarTendsto_of_forall_subseq`, `exists_iStarTendsto_subseq_not_iStarTendsto`: subsequence
  convergence criterion and counterexample showing subsequences of $\mathcal{I}^*$-convergent
  sequences need not $\mathcal{I}^*$-converge (Theorem 18 and Example 4).
- `intended_domain_joint_satisfiability`: joint satisfiability witness on concrete Euclidean
  product spaces and admissible proper ideals.

## Source correspondence

- `main.tex`:
  - `main.tex:454-464` (Definition): `isIStarSeparated_iff_t2Space`,
    `isIStarCompact_iff_isCompact`, `isSeqIStarCompact_iff_isSeqCompact`.
  - `main.tex:467-472` (Theorem 13): `IsIStarCompact.isICompact`,
    `IsICompact.isCompact`, `isIStarCompact_cofinal_iff_isICompact`,
    `isIStarCompact_iff_isICompact_of_noAccPt`,
    `isIStarCompact_iff_isICompact_of_sequentialSpace`,
    `exists_isDAdmissible_isICompact_not_isIStarCompact`,
    `exists_isProper_isIStarCompact_not_isICompact`, `exists_isIStarOpen_not_isIOpen`.
  - `main.tex:481-493` (Theorem 14 & Corollary 3): `IsIBounded.isIStarBounded`,
    `isIBounded_of_isBounded_range`, `isIStarBounded_of_isBounded_range`.
  - `main.tex:495-502` (Theorem 15): `isBounded_image_of_isSeqIStarContinuous`,
    `isIStarBounded_of_mem_image`.
  - `main.tex:504-512` (Lemma 1): `IsSeqIStarCompact.prod`, `isSeqIStarCompact_prod_iff`,
    `exists_isSeqIStarCompact_prod_not_isSeqIStarCompact`.
  - `main.tex:514-516` (Theorem 16): `IsSeqIStarCompact.image`, `IsSeqIStarCompact.range`.
  - `main.tex:517-529` (Theorem 17 & Corollary 4): `IsIStarOpen.anti`,
    `iStarTopology_eq`, `iStarTopology_le_of_le`.
  - `main.tex:530-544` (Theorem 18 & Example 4):
    `iStarTendsto_of_forall_subseq`, `exists_iStarTendsto_subseq_not_iStarTendsto`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2305_19647

section SeparationAndCompactness

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- $\mathcal{I}^*$-separation of $(X, \tau, \mathcal{I})$ is equivalent to the Hausdorff
property (`T2Space`) for the $\mathcal{I}^*$-sequential topology $\tau_{\mathcal{I}^*}$. -/
theorem isIStarSeparated_iff_t2Space (I : Order.Ideal (Set ℕ)) :
    IsIStarSeparated I X ↔ @T2Space X (iStarTopology I) := by
  refine ⟨fun h ↦ @T2Space.mk X (iStarTopology I) fun {_ _} hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · rcases h _ _ hxy with ⟨U, V, hU, hV, hxU, hyV, hdisj⟩
    exact ⟨U, V, (isOpen_iStarTopology_iff I U).mpr hU,
      (isOpen_iStarTopology_iff I V).mpr hV, hxU, hyV, hdisj⟩
  · rcases @t2_separation X (iStarTopology I) h x y hxy with ⟨U, V, hU, hV, hxU, hyV, hdisj⟩
    exact ⟨U, V, (isOpen_iStarTopology_iff I U).mp hU,
      (isOpen_iStarTopology_iff I V).mp hV, hxU, hyV, hdisj⟩

/-- $\mathcal{I}^*$-compactness of $F \subseteq X$ is equivalent to compactness (`IsCompact`) of
$F$ with respect to the $\mathcal{I}^*$-sequential topology $\tau_{\mathcal{I}^*}$. -/
theorem isIStarCompact_iff_isCompact (I : Order.Ideal (Set ℕ)) (F : Set X) :
    IsIStarCompact I F ↔ @IsCompact X (iStarTopology I) F := by
  classical
  refine ⟨fun h ↦ ?_, fun h 𝒞 h𝒞 hcov ↦ ?_⟩
  · rw [@isCompact_iff_finite_subcover X (iStarTopology I)]
    intro ι U hU hcov
    have hrange : ∀ V ∈ Set.range U, IsIStarOpen I V := by
      rintro _ ⟨i, rfl⟩
      exact (isOpen_iStarTopology_iff I (U i)).mp (hU i)
    rcases h (Set.range U) hrange (by rwa [Set.sUnion_range]) with ⟨ℱ, hℱsub, hℱcov⟩
    choose idx hidx using fun V (hV : V ∈ ℱ) ↦ hℱsub hV
    refine ⟨ℱ.attach.image fun V ↦ idx V.1 V.2, fun x hxF ↦ ?_⟩
    rcases Set.mem_iUnion₂.mp (hℱcov hxF) with ⟨V, hVℱ, hxV⟩
    refine Set.mem_iUnion₂.mpr ⟨idx V hVℱ, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨⟨V, hVℱ⟩, Finset.mem_attach _ _, rfl⟩
    · rwa [hidx V hVℱ]
  · have hcov' : F ⊆ ⋃ U : 𝒞, (U : Set X) := by
      rwa [← Set.sUnion_eq_iUnion]
    rcases @IsCompact.elim_finite_subcover X (iStarTopology I) F 𝒞 h (fun U ↦ (U : Set X))
      (fun U ↦ (isOpen_iStarTopology_iff I U.1).mpr (h𝒞 U.1 U.2)) hcov' with ⟨t, ht⟩
    refine ⟨t.image Subtype.val, ?_, fun x hxF ↦ ?_⟩
    · simp only [Finset.coe_image]
      rintro _ ⟨U, _, rfl⟩
      exact U.2
    · rcases Set.mem_iUnion₂.mp (ht hxF) with ⟨U, hUt, hxU⟩
      exact Set.mem_iUnion₂.mpr ⟨U.1, Finset.mem_image_of_mem _ hUt, hxU⟩

/-- For any ideal $\mathcal{I}$ on $\mathbb{N}$, sequential $\mathcal{I}^*$-compactness
coincides with classical sequential compactness (`IsSeqCompact`). -/
theorem isSeqIStarCompact_iff_isSeqCompact (I : Order.Ideal (Set ℕ)) (F : Set X) :
    IsSeqIStarCompact I F ↔ IsSeqCompact F := by
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · rcases h x hx with ⟨a, haF, φ, hφ, hlim⟩
    rw [iStarTendsto_iff_exists_nth] at hlim
    rcases hlim with ⟨M, _, hMinf, hnth⟩
    refine ⟨a, haF, φ ∘ Nat.nth (· ∈ M), hφ.comp (Nat.nth_strictMono hMinf), ?_⟩
    simpa [Function.comp_def] using hnth
  · rcases h hx with ⟨a, haF, φ, hφ, hlim⟩
    exact ⟨a, haF, φ, hφ, IStarTendsto.of_tendsto I hlim⟩

/-- **Theorem 13** (`main.tex:467-472`): When $\mathcal{I}$ is admissible,
every $\mathcal{I}^*$-compact subset $Y \subseteq X$ is $\mathcal{I}$-compact (since
$\tau_{\mathcal{I}} \subseteq \tau_{\mathcal{I}^*}$ by Theorem 5). -/
theorem IsIStarCompact.isICompact {I : Order.Ideal (Set ℕ)} (hI : I.IsDAdmissible)
    {F : Set X} (hF : IsIStarCompact I F) :
    IsICompact I F :=
  fun 𝒞 h𝒞 hcov ↦ hF 𝒞 (fun U hU ↦ (h𝒞 U hU).isIStarOpen hI) hcov

/-- For any proper ideal $\mathcal{I}$ on $\mathbb{N}$, every $\mathcal{I}$-compact subset
$F \subseteq X$ is compact in $(X, \tau)$ (since $\tau \subseteq \tau_{\mathcal{I}}$). -/
theorem IsICompact.isCompact {I : Order.Ideal (Set ℕ)} (hprop : I.IsProper)
    {F : Set X} (hF : IsICompact I F) :
    IsCompact F := by
  classical
  rw [isCompact_iff_finite_subcover]
  intro ι U hU hcov
  have hrange : ∀ V ∈ Set.range U, IsIOpen I V := by
    rintro _ ⟨i, rfl⟩
    exact IsOpen.isIOpen hprop (hU i)
  rcases hF (Set.range U) hrange (by rwa [Set.sUnion_range]) with ⟨ℱ, hℱsub, hℱcov⟩
  choose idx hidx using fun V (hV : V ∈ ℱ) ↦ hℱsub hV
  refine ⟨ℱ.attach.image fun V ↦ idx V.1 V.2, fun x hxF ↦ ?_⟩
  rcases Set.mem_iUnion₂.mp (hℱcov hxF) with ⟨V, hVℱ, hxV⟩
  refine Set.mem_iUnion₂.mpr ⟨idx V hVℱ, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨⟨V, hVℱ⟩, Finset.mem_attach _ _, rfl⟩
  · rwa [hidx V hVℱ]

/-- For the cofinite ideal $\mathcal{I}_{Fin} = \mathrm{Order.Ideal.cofinal}\ \mathbb{N}$
(matching Corollary 1, `main.tex:279-281`), $\mathcal{I}^*$-compactness and
$\mathcal{I}$-compactness coincide on every topological space $(X, \tau)$. -/
theorem isIStarCompact_cofinal_iff_isICompact (F : Set X) :
    IsIStarCompact (Order.Ideal.cofinal ℕ) F ↔ IsICompact (Order.Ideal.cofinal ℕ) F :=
  ⟨IsIStarCompact.isICompact Order.Ideal.isDAdmissible_cofinal,
    fun hF 𝒞 h𝒞 hcov ↦
      hF 𝒞 (fun U hU ↦ (isIOpen_cofinal_iff_isIStarOpen U).mpr (h𝒞 U hU)) hcov⟩

/-- On a space with no limit points and an admissible proper ideal $\mathcal{I}$,
$\mathcal{I}^*$-compactness and $\mathcal{I}$-compactness coincide. -/
theorem isIStarCompact_iff_isICompact_of_noAccPt {I : Order.Ideal (Set ℕ)} (hI : I.IsDAdmissible)
    (hprop : I.IsProper) (hno : ∀ x : X, ¬ AccPt x (𝓟 Set.univ)) (F : Set X) :
    IsIStarCompact I F ↔ IsICompact I F :=
  ⟨IsIStarCompact.isICompact hI,
    fun hF 𝒞 h𝒞 hcov ↦ hF 𝒞 (fun U hU ↦ (h𝒞 U hU).isIOpen_of_noAccPt hI hprop hno) hcov⟩

/-- On a sequential topological space (in particular, any first-countable or pseudometric space) and
an admissible proper ideal $\mathcal{I}$, $\mathcal{I}^*$-compactness and $\mathcal{I}$-compactness
coincide. -/
theorem isIStarCompact_iff_isICompact_of_sequentialSpace [SequentialSpace X]
    {I : Order.Ideal (Set ℕ)} (hI : I.IsDAdmissible) (hprop : I.IsProper) (F : Set X) :
    IsIStarCompact I F ↔ IsICompact I F := by
  refine ⟨IsIStarCompact.isICompact hI, fun hF 𝒞 h𝒞 hcov ↦ ?_⟩
  refine hF 𝒞 (fun U hU ↦ ?_) hcov
  exact IsOpen.isIOpen hprop ((isIStarOpen_iff_isOpen I U).mp (h𝒞 U hU))

/-- Counterexample (under standard Lean axioms) to **Theorem 13** as literally stated in
`main.tex:467-468` (which omits properness of $\mathcal{I}$): for the improper admissible ideal
$\mathcal{I} = \top = \mathcal{P}(\mathbb{N})$ on $(\mathbb{R}, \tau_e)$, the whole space
$Y = \mathbb{R}$ is $\mathcal{I}$-compact (the only $\mathcal{I}$-open sets are $\emptyset$ and
$\mathbb{R}$), yet $Y = \mathbb{R}$ is not $\mathcal{I}^*$-compact. -/
theorem exists_isDAdmissible_isICompact_not_isIStarCompact :
    ∃ (X : Type) (_ : TopologicalSpace X) (I : Order.Ideal (Set ℕ)) (Y : Set X),
      I.IsDAdmissible ∧ IsICompact I Y ∧ ¬ IsIStarCompact I Y := by
  classical
  let I : Order.Ideal (Set ℕ) := ⊤
  have hI_adm : I.IsDAdmissible := by
    rw [Order.Ideal.isDAdmissible_nat_iff]
    intro _
    trivial
  have hIComp : IsICompact I (Set.univ : Set ℝ) := by
    intro 𝒞 h𝒞 hcov
    rcases Set.mem_sUnion.mp (hcov (Set.mem_univ (0 : ℝ))) with ⟨U₀, hU₀𝒞, h0U₀⟩
    have hU₀_univ : U₀ = Set.univ := by
      ext x
      refine ⟨fun _ ↦ Set.mem_univ x, fun _ ↦ ?_⟩
      by_contra hxU₀
      have hU₀_closed : iClosure I U₀ᶜ = U₀ᶜ := h𝒞 U₀ hU₀𝒞
      have h0_cl : (0 : ℝ) ∈ iClosure I U₀ᶜ := by
        refine ⟨fun _ ↦ x, fun _ ↦ hxU₀, ?_⟩
        rw [Order.Ideal.toFilter_top]
        exact tendsto_bot
      rw [hU₀_closed] at h0_cl
      exact h0_cl h0U₀
    refine ⟨{U₀}, by simpa using hU₀𝒞, fun x _ ↦ ?_⟩
    simp [hU₀_univ]
  have hNotIStarComp : ¬ IsIStarCompact I (Set.univ : Set ℝ) := by
    intro hcomp
    let B : ℕ → Set ℝ := fun n ↦ Metric.ball (0 : ℝ) ((n : ℝ) + 1)
    have hB_open : ∀ U ∈ Set.range B, IsIStarOpen I U := by
      rintro _ ⟨n, rfl⟩
      exact IsOpen.isIStarOpen I Metric.isOpen_ball
    have hB_cov : (Set.univ : Set ℝ) ⊆ ⋃₀ Set.range B := by
      intro x _
      obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
      refine Set.mem_sUnion.mpr ⟨B n, ⟨n, rfl⟩, ?_⟩
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    rcases hcomp (Set.range B) hB_open hB_cov with ⟨ℱ, hℱsub, hℱcov⟩
    choose idx hidx using fun U (hU : U ∈ ℱ) ↦ hℱsub hU
    let M : ℕ := ℱ.attach.sup fun U ↦ idx U.1 U.2
    have hmem := hℱcov (Set.mem_univ ((M : ℝ) + 2))
    rcases Set.mem_iUnion₂.mp hmem with ⟨U, hUℱ, hxU⟩
    rw [← hidx U hUℱ, Metric.mem_ball, Real.dist_eq, sub_zero] at hxU
    have hpos : (0 : ℝ) ≤ (M : ℝ) + 2 := by positivity
    rw [abs_of_nonneg hpos] at hxU
    have hleM : idx U hUℱ ≤ M :=
      Finset.le_sup (f := fun V : {V // V ∈ ℱ} ↦ idx V.1 V.2) (Finset.mem_attach ℱ ⟨U, hUℱ⟩)
    have hleM' : (idx U hUℱ : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hleM
    linarith
  exact ⟨ℝ, inferInstance, I, Set.univ, hI_adm, hIComp, hNotIStarComp⟩

/-- Sharpness of admissibility (`I.IsDAdmissible`) in `IsIStarCompact.isICompact`: for the proper
non-admissible bottom ideal $\mathcal{I} = \{\emptyset\}$, the compact interval $[0, 1] \subseteq
\mathbb{R}$ is $\mathcal{I}^*$-compact, yet not $\mathcal{I}$-compact (every singleton in
$\mathbb{R}$ is $\mathcal{I}$-open). -/
theorem exists_isProper_isIStarCompact_not_isICompact :
    ∃ (X : Type) (_ : TopologicalSpace X) (I : Order.Ideal (Set ℕ)) (Y : Set X),
      I.IsProper ∧ ¬ I.IsDAdmissible ∧ IsIStarCompact I Y ∧ ¬ IsICompact I Y := by
  let I : Order.Ideal (Set ℕ) := (⊤ : Filter ℕ).toIdeal
  have hprop : I.IsProper := by
    rw [Filter.isProper_toIdeal_iff, Filter.neBot_iff]
    intro hbot
    have hemp : (∅ : Set ℕ) ∈ (⊤ : Filter ℕ) := by
      rw [hbot]
      exact Filter.mem_bot
    rw [Filter.mem_top] at hemp
    exact Set.notMem_empty (0 : ℕ) (by rw [hemp]; trivial)
  have hnot_adm : ¬ I.IsDAdmissible := by
    rw [Order.Ideal.isDAdmissible_nat_iff]
    intro hadm
    have h0 : ({0} : Set ℕ) ∈ I := hadm 0
    rw [Filter.mem_toIdeal_iff, Filter.mem_top] at h0
    have h0_compl : (0 : ℕ) ∈ ({0} : Set ℕ)ᶜ := by
      rw [h0]
      trivial
    exact h0_compl rfl
  let Y : Set ℝ := Set.Icc 0 1
  have hIStarComp : IsIStarCompact I Y := by
    rw [isIStarCompact_iff_isCompact]
    have htop : (iStarTopology I : TopologicalSpace ℝ) = (inferInstance : TopologicalSpace ℝ) := by
      refine TopologicalSpace.ext_iff.mpr fun U ↦ ?_
      rw [isOpen_iStarTopology_iff, isIStarOpen_iff_isOpen]
    rw [htop]
    exact isCompact_Icc
  have hNotIComp : ¬ IsICompact I Y := by
    intro hcomp
    let 𝒞 : Set (Set ℝ) := Set.range fun x : ℝ ↦ ({x} : Set ℝ)
    have h𝒞_iopen : ∀ U ∈ 𝒞, IsIOpen I U := by
      rintro _ ⟨x, rfl⟩
      rw [isIOpen_iff, isIClosed_iff]
      refine Subset.antisymm ?_ fun y hy ↦ ⟨fun _ ↦ y, fun _ ↦ hy, tendsto_const_nhds⟩
      rintro y ⟨u, hu, hlim⟩
      by_contra hyx
      have hy_eq : y = x := Classical.not_not.mp hyx
      subst hy_eq
      have hu0_ne : u 0 ≠ y := hu 0
      have hpos : 0 < dist (u 0) y := dist_pos.mpr hu0_ne
      rw [Order.Ideal.tendsto_toFilter_iff] at hlim
      have hmem : {n : ℕ | u n ∉ Metric.ball y (dist (u 0) y)} ∈ I :=
        hlim (Metric.ball y (dist (u 0) y)) (Metric.ball_mem_nhds y hpos)
      rw [Filter.mem_toIdeal_iff, Filter.mem_top] at hmem
      have h0_compl : (0 : ℕ) ∈ {n : ℕ | u n ∉ Metric.ball y (dist (u 0) y)}ᶜ := by
        rw [hmem]
        trivial
      have h0_in : u 0 ∈ Metric.ball y (dist (u 0) y) := Classical.not_not.mp h0_compl
      rw [Metric.mem_ball] at h0_in
      exact lt_irrefl _ h0_in
    have h𝒞_cov : Y ⊆ ⋃₀ 𝒞 := fun x _ ↦ ⟨{x}, ⟨x, rfl⟩, rfl⟩
    rcases hcomp 𝒞 h𝒞_iopen h𝒞_cov with ⟨ℱ, hℱsub, hℱcov⟩
    have hY_fin : Y.Finite := by
      refine (Set.Finite.biUnion (Finset.finite_toSet ℱ) fun U hU ↦ ?_).subset hℱcov
      rcases hℱsub hU with ⟨x, rfl⟩
      exact Set.finite_singleton x
    have hY_inf : Y.Infinite := by
      refine Set.infinite_of_injective_forall_mem
        (f := fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) ?_ ?_
      · intro a b hab
        dsimp only at hab
        have ha : (0 : ℝ) < (a : ℝ) + 2 := by positivity
        have hb : (0 : ℝ) < (b : ℝ) + 2 := by positivity
        have h1 : (a : ℝ) + 2 = (b : ℝ) + 2 := by
          have := (div_eq_div_iff ha.ne' hb.ne').mp hab
          linarith
        have h2 : (a : ℝ) = (b : ℝ) := by linarith
        exact Nat.cast_inj.mp h2
      · intro n
        refine ⟨by positivity, ?_⟩
        rw [div_le_one (by positivity)]
        linarith
    exact hY_inf hY_fin
  exact ⟨ℝ, inferInstance, I, Y, hprop, hnot_adm, hIStarComp, hNotIComp⟩

/-- Counterexample to the inclusion step ($\tau_{\mathcal{I}^*} \subseteq \tau_{\mathcal{I}}$)
used in the proof of **Theorem 13** (`main.tex:467-472`): on `Option ℕ` where open neighborhoods
of `none` have `{n : ℕ | some n ∈ V} ∈ U_ultra` for a non-principal ultrafilter `U_ultra` and
`I = (U_ultra : Filter ℕ).toIdeal`, the singleton `{none}` is $\mathcal{I}^*$-open
(`IsIStarOpen I {none}`) because no sequence in `Set.range some` has a subsequence converging to
`none`, yet `{none}` is not $\mathcal{I}$-open (`¬ IsIOpen I {none}`) because `n ↦ some n`
$\mathcal{I}$-converges to `none`. -/
theorem exists_isIStarOpen_not_isIOpen :
    ∃ (X : Type) (_ : TopologicalSpace X) (I : Order.Ideal (Set ℕ)) (U : Set X),
      I.IsDAdmissible ∧ I.IsProper ∧ IsIStarOpen I U ∧ ¬ IsIOpen I U := by
  let U_ultra : Ultrafilter ℕ := Ultrafilter.of (Filter.cofinite : Filter ℕ)
  let I : Order.Ideal (Set ℕ) := (U_ultra : Filter ℕ).toIdeal
  have hI_adm : I.IsDAdmissible := by
    rw [Order.Ideal.isDAdmissible_iff_toFilter_le_atTop, Filter.toFilter_toIdeal,
      ← Nat.cofinite_eq_atTop]
    exact Ultrafilter.of_le (Filter.cofinite : Filter ℕ)
  have hI_prop : I.IsProper := Filter.isProper_toIdeal_iff.mpr U_ultra.neBot
  let τ : TopologicalSpace (Option ℕ) :=
    { IsOpen := fun V ↦ none ∈ V → {n : ℕ | some n ∈ V} ∈ (U_ultra : Filter ℕ)
      isOpen_univ := fun _ ↦ Filter.univ_mem
      isOpen_inter := fun U V hU hV hUV ↦ Filter.inter_mem (hU hUV.1) (hV hUV.2)
      isOpen_sUnion := fun 𝒮 h𝒮 ⟨U₀, hU₀𝒮, hnone⟩ ↦
        Filter.mem_of_superset (h𝒮 U₀ hU₀𝒮 hnone) fun _ hn ↦ ⟨U₀, hU₀𝒮, hn⟩ }
  let U : Set (Option ℕ) := {none}
  have hU_istar : @IsIStarOpen (Option ℕ) τ I U := by
    rw [@isIStarOpen_iff_seqOpen (Option ℕ) τ I]
    intro u a hu hlim
    by_contra haU
    have ha_eq : a = none := Classical.not_not.mp haU
    subst ha_eq
    have hu_some : ∀ n, ∃ m : ℕ, u n = some m := by
      intro n
      cases h : u n with
      | none => exact False.elim (hu n h)
      | some m => exact ⟨m, rfl⟩
    choose seq hseq using hu_some
    by_cases hfin : (Set.range seq).Finite
    · have := hfin.fintype
      obtain ⟨m₀, hm₀_inf⟩ :=
        Finite.exists_infinite_fiber (f := fun k : ℕ ↦ (⟨seq k, ⟨k, rfl⟩⟩ : Set.range seq))
      have hV_open : @IsOpen (Option ℕ) τ ({none} ∪ {x : Option ℕ | x ≠ some m₀.1}) := by
        intro _
        have hsub :
            ({m₀.1} : Set ℕ)ᶜ ⊆ {n : ℕ | some n ∈ ({none} ∪ {x : Option ℕ | x ≠ some m₀.1})} := by
          intro n hn
          right
          simpa using hn
        refine Filter.mem_of_superset (Ultrafilter.of_le (Filter.cofinite : Filter ℕ) ?_) hsub
        rw [Filter.mem_cofinite, compl_compl]
        exact Set.finite_singleton m₀.1
      rw [tendsto_nhds] at hlim
      rcases Filter.eventually_atTop.mp
        (hlim ({none} ∪ {x : Option ℕ | x ≠ some m₀.1}) hV_open (Or.inl rfl)) with ⟨N, hN⟩
      obtain ⟨k, hk_fib, hkN⟩ :=
        ((Set.infinite_coe_iff.mp hm₀_inf).sdiff (Set.finite_Iic N)).nonempty
      have hseq_eq : seq k = m₀.1 := congrArg Subtype.val hk_fib
      have hmem := hN k (Nat.not_le.mp hkN).le
      rw [hseq, hseq_eq] at hmem
      rcases hmem with h1 | h2
      · cases h1
      · exact h2 rfl
    · have hinf : (Set.range seq).Infinite := hfin
      have hex_sub : ∀ N : ℕ, ∃ k ≥ N, ∀ j < N, seq k ≠ seq j := by
        intro N
        have hdiff : ((Set.range seq) \ (Finset.range N).image seq).Infinite :=
          hinf.sdiff (Finset.finite_toSet _)
        rcases hdiff.nonempty with ⟨y, ⟨k, rfl⟩, hy_not⟩
        simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio,
          not_exists, not_and] at hy_not
        refine ⟨k, ?_, fun j hj hEq ↦ hy_not j hj hEq.symm⟩
        by_contra hkN
        exact hy_not k (Nat.not_le.mp hkN) rfl
      let ψ : ℕ → ℕ := Nat.rec 0 fun n prev ↦
        Nat.find (hex_sub (max (prev + 1) (n + 1)))
      have hψ_step : ∀ n, max (ψ n + 1) (n + 1) ≤ ψ (n + 1) ∧
          ∀ j < max (ψ n + 1) (n + 1), seq (ψ (n + 1)) ≠ seq j :=
        fun n ↦ Nat.find_spec (hex_sub (max (ψ n + 1) (n + 1)))
      have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun n ↦
        Nat.lt_of_succ_le ((le_max_left _ _).trans (hψ_step n).1)
      have hseqψ_inj : Function.Injective (seq ∘ ψ) := by
        intro a b hab
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exfalso
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hlt
          have hbound : ψ (a + m) + 1 ≤ max (ψ (a + m) + 1) (a + m + 1) := le_max_left _ _
          have hle : ψ a < max (ψ (a + m) + 1) (a + m + 1) :=
            lt_of_le_of_lt (hψ_mono.monotone (Nat.le_add_right a m)) (Nat.lt_of_succ_le hbound)
          exact (hψ_step (a + m)).2 (ψ a) hle hab.symm
        · rfl
        · exfalso
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hgt
          have hbound : ψ (b + m) + 1 ≤ max (ψ (b + m) + 1) (b + m + 1) := le_max_left _ _
          have hle : ψ b < max (ψ (b + m) + 1) (b + m + 1) :=
            lt_of_le_of_lt (hψ_mono.monotone (Nat.le_add_right b m)) (Nat.lt_of_succ_le hbound)
          exact (hψ_step (b + m)).2 (ψ b) hle hab
      let A : Set ℕ := Set.range fun j : ℕ ↦ seq (ψ (2 * j))
      let B : Set ℕ := Set.range fun j : ℕ ↦ seq (ψ (2 * j + 1))
      have hAB_disj : Disjoint A B := by
        rw [Set.disjoint_left]
        rintro _ ⟨j₁, rfl⟩ ⟨j₂, hEq⟩
        have hinj : 2 * j₁ = 2 * j₂ + 1 :=
          hseqψ_inj (show (seq ∘ ψ) (2 * j₁) = (seq ∘ ψ) (2 * j₂ + 1) from hEq.symm)
        omega
      have hS_ultra : Aᶜ ∈ (U_ultra : Filter ℕ) ∨ Bᶜ ∈ (U_ultra : Filter ℕ) := by
        rcases Ultrafilter.mem_or_compl_mem U_ultra A with hA | hAc
        · right
          exact Filter.mem_of_superset hA (Set.disjoint_left.mp hAB_disj)
        · exact Or.inl hAc
      rcases hS_ultra with hAc | hBc
      · let V : Set (Option ℕ) := {none} ∪ {x : Option ℕ | ∀ n : ℕ, x = some n → n ∈ Aᶜ}
        have hV_open : @IsOpen (Option ℕ) τ V := by
          intro _
          refine Filter.mem_of_superset hAc fun n hnA ↦ Or.inr fun m hm ↦ ?_
          cases hm
          exact hnA
        rw [tendsto_nhds] at hlim
        rcases Filter.eventually_atTop.mp (hlim V hV_open (Or.inl rfl)) with ⟨N, hN⟩
        have hleN : N ≤ 2 * N := by omega
        have hk_ge : N ≤ ψ (2 * N) := hleN.trans (hψ_mono.id_le (2 * N))
        have hmem := hN (ψ (2 * N)) hk_ge
        rw [hseq] at hmem
        rcases hmem with h1 | h2
        · cases h1
        · exact h2 (seq (ψ (2 * N))) rfl ⟨N, rfl⟩
      · let V : Set (Option ℕ) := {none} ∪ {x : Option ℕ | ∀ n : ℕ, x = some n → n ∈ Bᶜ}
        have hV_open : @IsOpen (Option ℕ) τ V := by
          intro _
          refine Filter.mem_of_superset hBc fun n hnB ↦ Or.inr fun m hm ↦ ?_
          cases hm
          exact hnB
        rw [tendsto_nhds] at hlim
        rcases Filter.eventually_atTop.mp (hlim V hV_open (Or.inl rfl)) with ⟨N, hN⟩
        have hleN : N ≤ 2 * N + 1 := by omega
        have hk_ge : N ≤ ψ (2 * N + 1) := hleN.trans (hψ_mono.id_le (2 * N + 1))
        have hmem := hN (ψ (2 * N + 1)) hk_ge
        rw [hseq] at hmem
        rcases hmem with h1 | h2
        · cases h1
        · exact h2 (seq (ψ (2 * N + 1))) rfl ⟨N, rfl⟩
  have hU_not_iopen : ¬ @IsIOpen (Option ℕ) τ I U := by
    intro hiopen
    rw [@isIOpen_iff (Option ℕ) τ, @isIClosed_iff (Option ℕ) τ] at hiopen
    let u : ℕ → Option ℕ := fun n ↦ some n
    have huUc : ∀ n, u n ∈ Uᶜ := by
      intro n hnU
      cases hnU
    have hulim : @Filter.Tendsto ℕ (Option ℕ) u I.toFilter (@nhds (Option ℕ) τ none) := by
      rw [tendsto_nhds]
      intro V hV hnoneV
      rw [Filter.toFilter_toIdeal]
      exact hV hnoneV
    have hnoneUc : none ∈ Uᶜ := by
      rw [← hiopen]
      exact ⟨u, huUc, hulim⟩
    exact hnoneUc rfl
  exact ⟨Option ℕ, τ, I, U, hI_adm, hI_prop, hU_istar, hU_not_iopen⟩

end SeparationAndCompactness

section BoundednessResults

variable {E : Type*} [SeminormedAddCommGroup E]

/-- **Theorem 14** (`main.tex:481-486`): Every $\mathcal{I}$-bounded sequence in a normed space
is $\mathcal{I}^*$-bounded. -/
theorem IsIBounded.isIStarBounded {I : Order.Ideal (Set ℕ)} {x : ℕ → E}
    (hx : IsIBounded I x) : IsIStarBounded I x := by
  rcases hx with ⟨N, hNpos, hNI⟩
  rw [isIStarBounded_iff_exists_pos]
  let M : Set ℕ := {n : ℕ | ‖x n‖ ≤ N}
  have hM : M ∈ I.toFilter := by
    rw [Order.Ideal.mem_toFilter_iff]
    have hcompl : Mᶜ = {n : ℕ | N < ‖x n‖} := by
      ext n
      simp [M]
    rw [hcompl]
    exact hNI
  exact ⟨M, hM, N, hNpos, fun m hm ↦ hm⟩

/-- Every norm-bounded sequence is $\mathcal{I}$-bounded for any ideal. -/
theorem isIBounded_of_isBounded_range {I : Order.Ideal (Set ℕ)} {x : ℕ → E}
    (hb : Bornology.IsBounded (Set.range x)) : IsIBounded I x := by
  rcases hb.subset_closedBall (0 : E) with ⟨r, hr⟩
  refine ⟨max r 1, by positivity, ?_⟩
  have hemp : {n : ℕ | max r 1 < ‖x n‖} = ∅ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    have hmem : x n ∈ Metric.closedBall (0 : E) r := hr ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left r 1)
  rw [hemp]
  exact I.bot_mem

/-- **Corollary 3** (`main.tex:488-493`): Every bounded sequence in a normed space is
$\mathcal{I}^*$-bounded. -/
theorem isIStarBounded_of_isBounded_range {I : Order.Ideal (Set ℕ)} {x : ℕ → E}
    (hb : Bornology.IsBounded (Set.range x)) : IsIStarBounded I x :=
  (isIBounded_of_isBounded_range hb).isIStarBounded

end BoundednessResults

section CompactnessPreservationAndSubsequences

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Theorem 15** (`main.tex:495-502`): If $f : X \to \mathbb{R}$ is sequentially
$\mathcal{I}^*$-continuous and $A \subseteq X$ is sequentially $\mathcal{I}^*$-compact, then
$f(A)$ is bounded in $\mathbb{R}$. -/
theorem isBounded_image_of_isSeqIStarContinuous {I : Order.Ideal (Set ℕ)}
    {f : X → ℝ} (hf : IsSeqIStarContinuous I f) {A : Set X} (hA : IsSeqIStarCompact I A) :
    Bornology.IsBounded (f '' A) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
  by_contra hnot
  push Not at hnot
  have hex : ∀ n : ℕ, ∃ x ∈ A, (n : ℝ) < |f x| := by
    intro n
    have hnsub : ¬ (f '' A ⊆ Metric.closedBall (0 : ℝ) n) := hnot n
    rw [Set.not_subset] at hnsub
    rcases hnsub with ⟨y, ⟨x, hxA, rfl⟩, hyball⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at hyball
    exact ⟨x, hxA, hyball⟩
  choose x hxA hxn using hex
  rcases hA x hxA with ⟨a, _, φ, hφ, hlim⟩
  have hflim : IStarTendsto I (f ∘ x ∘ φ) (f a) := hf (x ∘ φ) a hlim
  rw [iStarTendsto_iff_exists_nth] at hflim
  rcases hflim with ⟨M, _, hMinf, hnth⟩
  rw [Filter.tendsto_atTop'] at hnth
  rcases hnth (Metric.ball (f a) 1) (Metric.ball_mem_nhds (f a) zero_lt_one) with ⟨K, hK⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (|f a| + 1)
  let k : ℕ := max K N
  have hball := hK k (le_max_left K N)
  rw [Metric.mem_ball, Real.dist_eq] at hball
  let m : ℕ := φ (Nat.nth (· ∈ M) k)
  have hball' : |f (x m) - f a| < 1 := hball
  have hm_ge_k : k ≤ m :=
    le_trans ((Nat.nth_strictMono hMinf).id_le k) (hφ.id_le _)
  have hgt : (m : ℝ) < |f (x m)| := hxn m
  have habs_le : |f (x m)| ≤ |f (x m) - f a| + |f a| := by
    calc |f (x m)| = |(f (x m) - f a) + f a| := by ring_nf
      _ ≤ |f (x m) - f a| + |f a| := abs_add_le _ _
  have hN_le : (N : ℝ) ≤ (m : ℝ) := by
    have : N ≤ m := (le_max_right K N).trans hm_ge_k
    exact Nat.cast_le.mpr this
  linarith

/-- Corollary to **Theorem 15** (`main.tex:495-502`): Under the hypotheses of Theorem 15, every
sequence taking values in $f(A)$ is $\mathcal{I}^*$-bounded. -/
theorem isIStarBounded_of_mem_image {I : Order.Ideal (Set ℕ)}
    {f : X → ℝ} (hf : IsSeqIStarContinuous I f) {A : Set X} (hA : IsSeqIStarCompact I A)
    {y : ℕ → ℝ} (hy : ∀ n, y n ∈ f '' A) :
    IsIStarBounded I y := by
  refine isIStarBounded_of_isBounded_range ?_
  exact (isBounded_image_of_isSeqIStarContinuous hf hA).subset
    (Set.range_subset_iff.mpr hy)

/-- Product preservation of sequential $\mathcal{I}^*$-compactness for arbitrary subsets. -/
theorem IsSeqIStarCompact.prod {I : Order.Ideal (Set ℕ)} {A : Set X} {B : Set Y}
    (hA : IsSeqIStarCompact I A) (hB : IsSeqIStarCompact I B) :
    IsSeqIStarCompact I (A ×ˢ B) := by
  rw [isSeqIStarCompact_iff_isSeqCompact] at hA hB ⊢
  intro z hz
  rcases hA (fun n ↦ (hz n).1) with ⟨a, haA, φ₁, hφ₁, hlim₁⟩
  rcases hB (fun k ↦ (hz (φ₁ k)).2) with ⟨b, hbB, φ₂, hφ₂, hlim₂⟩
  refine ⟨(a, b), ⟨haA, hbB⟩, φ₁ ∘ φ₂, hφ₁.comp hφ₂, ?_⟩
  exact (hlim₁.comp hφ₂.tendsto_atTop).prodMk_nhds hlim₂

/-- **Lemma 1** (`main.tex:504-512`): Nonempty topological spaces $X$ and $Y$ are sequentially
$\mathcal{I}^*$-compact if and only if $X \times Y$ is sequentially $\mathcal{I}^*$-compact. -/
theorem isSeqIStarCompact_prod_iff [Nonempty X] [Nonempty Y] (I : Order.Ideal (Set ℕ)) :
    (IsSeqIStarCompact I (Set.univ : Set X) ∧ IsSeqIStarCompact I (Set.univ : Set Y)) ↔
      IsSeqIStarCompact I (Set.univ : Set (X × Y)) := by
  refine ⟨fun ⟨hX, hY⟩ ↦ ?_, fun hXY ↦ ⟨?_, ?_⟩⟩
  · have h := hX.prod hY
    rwa [Set.univ_prod_univ] at h
  · rw [isSeqIStarCompact_iff_isSeqCompact] at hXY ⊢
    intro x _
    let y₀ : Y := Classical.arbitrary Y
    rcases hXY (x := fun n ↦ (x n, y₀)) (fun _ ↦ Set.mem_univ _) with ⟨p, _, φ, hφ, hlim⟩
    exact ⟨p.1, Set.mem_univ _, φ, hφ, continuous_fst.continuousAt.tendsto.comp hlim⟩
  · rw [isSeqIStarCompact_iff_isSeqCompact] at hXY ⊢
    intro y _
    let x₀ : X := Classical.arbitrary X
    rcases hXY (x := fun n ↦ (x₀, y n)) (fun _ ↦ Set.mem_univ _) with ⟨p, _, φ, hφ, hlim⟩
    exact ⟨p.2, Set.mem_univ _, φ, hφ, continuous_snd.continuousAt.tendsto.comp hlim⟩

/-- Without `[Nonempty X] [Nonempty Y]`, the reverse implication of **Lemma 1**
(`main.tex:504-512`) fails: `Empty × ℝ` is vacuously sequentially $\mathcal{I}^*$-compact,
whereas `ℝ` is not sequentially $\mathcal{I}^*$-compact. -/
theorem exists_isSeqIStarCompact_prod_not_isSeqIStarCompact (I : Order.Ideal (Set ℕ)) :
    IsSeqIStarCompact I (Set.univ : Set (Empty × ℝ)) ∧
      ¬ IsSeqIStarCompact I (Set.univ : Set ℝ) := by
  refine ⟨fun z _ ↦ Empty.elim (z 0).1, fun hR ↦ ?_⟩
  rw [isSeqIStarCompact_iff_isSeqCompact] at hR
  rcases hR (x := fun n : ℕ ↦ (n : ℝ)) (fun _ ↦ Set.mem_univ _) with ⟨a, _, φ, hφ, hlim⟩
  rw [Metric.tendsto_atTop] at hlim
  rcases hlim 1 zero_lt_one with ⟨N, hN⟩
  obtain ⟨K, hK⟩ := exists_nat_gt (|a| + 1)
  let k : ℕ := max N K
  have hball : |(φ k : ℝ) - a| < 1 := by
    simpa [Real.dist_eq] using hN k (le_max_left N K)
  have hk_le : (k : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (hφ.id_le k)
  have hK_le : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_max_right N K)
  have hle : (φ k : ℝ) ≤ |((φ k : ℝ) - a)| + |a| := by
    calc (φ k : ℝ) = |((φ k : ℝ) - a) + a| := by
          rw [sub_add_cancel, abs_of_nonneg (Nat.cast_nonneg _)]
      _ ≤ |((φ k : ℝ) - a)| + |a| := abs_add_le _ _
  linarith

/-- **Theorem 16** (`main.tex:514-516`): The image of a sequentially $\mathcal{I}^*$-compact
subset under a sequentially $\mathcal{I}^*$-continuous mapping is sequentially
$\mathcal{I}^*$-compact. -/
theorem IsSeqIStarCompact.image {I : Order.Ideal (Set ℕ)} {A : Set X}
    (hA : IsSeqIStarCompact I A) {f : X → Y} (hf : IsSeqIStarContinuous I f) :
    IsSeqIStarCompact I (f '' A) := by
  intro y hy
  choose x hxA hfx using hy
  rcases hA x hxA with ⟨a, haA, φ, hφ, hlim⟩
  refine ⟨f a, ⟨a, haA, rfl⟩, φ, hφ, ?_⟩
  have hflim : IStarTendsto I (f ∘ x ∘ φ) (f a) := hf (x ∘ φ) a hlim
  have heq : y ∘ φ = f ∘ x ∘ φ := by
    ext k
    exact (hfx (φ k)).symm
  rwa [heq]

/-- Specialization of **Theorem 16** (`main.tex:514-516`) to $A = X$: the range of a
sequentially $\mathcal{I}^*$-continuous map on a sequentially $\mathcal{I}^*$-compact space is
sequentially $\mathcal{I}^*$-compact. -/
theorem IsSeqIStarCompact.range {I : Order.Ideal (Set ℕ)}
    (hX : IsSeqIStarCompact I (Set.univ : Set X)) {f : X → Y}
    (hf : IsSeqIStarContinuous I f) :
    IsSeqIStarCompact I (Set.range f) := by
  simpa using hX.image hf

/-- **Theorem 17** (`main.tex:517-524`): If $\mathcal{I} \subseteq \mathcal{J}$ are two ideals of
$\mathbb{N}$ and $U \subseteq X$ is $\mathcal{J}^*$-open, then $U$ is $\mathcal{I}^*$-open. -/
theorem IsIStarOpen.anti {I J : Order.Ideal (Set ℕ)} (hIJ : I ≤ J) {U : Set X}
    (hU : IsIStarOpen J U) : IsIStarOpen I U := by
  rw [isIStarOpen_iff, isIStarClosed_iff] at hU ⊢
  refine Subset.antisymm ?_ (subset_iStarClosure I Uᶜ)
  rintro x ⟨u, hu, hlim⟩
  rw [← hU]
  exact ⟨u, hu, hlim.mono hIJ⟩

/-- For any two ideals $\mathcal{I}, \mathcal{J}$ on $\mathbb{N}$, the $\mathcal{I}^*$-sequential
topologies $\tau_{\mathcal{I}^*}$ and $\tau_{\mathcal{J}^*}$ coincide (both equal the sequential
coreflection of $\tau$). -/
theorem iStarTopology_eq (I J : Order.Ideal (Set ℕ)) :
    (iStarTopology I : TopologicalSpace X) = iStarTopology J := by
  refine TopologicalSpace.ext_iff.mpr fun U ↦ ?_
  rw [isOpen_iStarTopology_iff, isOpen_iStarTopology_iff,
    isIStarOpen_iff_seqOpen, isIStarOpen_iff_seqOpen]

/-- **Corollary 4** (`main.tex:526-529`): If $\mathcal{I} \subseteq \mathcal{J}$ are two ideals
of $\mathbb{N}$, then every $\mathcal{J}^*$-open set is $\mathcal{I}^*$-open, so
`iStarTopology I ≤ iStarTopology J` (and by `iStarTopology_eq`, both topologies coincide). -/
theorem iStarTopology_le_of_le {I J : Order.Ideal (Set ℕ)} (hIJ : I ≤ J) :
    (iStarTopology I : TopologicalSpace X) ≤ iStarTopology J :=
  fun _ hU ↦ (isOpen_iStarTopology_iff _ _).mpr
    (IsIStarOpen.anti hIJ ((isOpen_iStarTopology_iff _ _).mp hU))

/-- **Theorem 18** (`main.tex:530-535`): If every subsequence of $(x_n)$ is
$\mathcal{I}^*$-convergent to $x_0$, then $(x_n)$ is $\mathcal{I}^*$-convergent to $x_0$. -/
theorem iStarTendsto_of_forall_subseq {I : Order.Ideal (Set ℕ)} {x : ℕ → X} {a : X}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → IStarTendsto I (x ∘ φ) a) :
    IStarTendsto I x a :=
  h id strictMono_id

/-- **Example 4** (`main.tex:537-544`): In $(\mathbb{R}, \tau_e)$, for the admissible proper
ideal `Order.Ideal.evenExtensionIdeal`, the sequence $y_n = \frac{1}{n+1}$ on odd $n$ and
$y_n = 2^n$ on even $n$ is $\mathcal{I}^*$-convergent to $0$, whereas its subsequence
$y_{2k} = 2^{2k}$ is not $\mathcal{I}^*$-convergent to $0$ (nor to any real limit). -/
theorem exists_iStarTendsto_subseq_not_iStarTendsto :
    let I := Order.Ideal.evenExtensionIdeal
    let y : ℕ → ℝ := fun n ↦ if Even n then (2 : ℝ) ^ n else 1 / ((n : ℝ) + 1)
    let φ : ℕ → ℕ := fun k ↦ 2 * k
    IStarTendsto I y 0 ∧ StrictMono φ ∧ ∀ a : ℝ, ¬ IStarTendsto I (y ∘ φ) a := by
  intro I y φ
  refine ⟨?_, fun a b hab ↦ Nat.mul_lt_mul_of_pos_left hab Nat.two_pos, fun a hlim ↦ ?_⟩
  · let M : Set ℕ := {n : ℕ | ¬ Even n}
    have hM : M ∈ I.toFilter := by
      rw [Order.Ideal.mem_toFilter_iff, Order.Ideal.mem_evenExtensionIdeal_iff]
      have hcompl : Mᶜ = Set.range (2 * · : ℕ → ℕ) := by
        ext n
        simp [M, even_iff_exists_two_mul]
      rw [hcompl, Set.sdiff_self]
      exact Set.finite_empty
    refine ⟨M, hM, infinite_of_mem_toFilter Order.Ideal.isDAdmissible_evenExtensionIdeal
      Order.Ideal.isNontrivial_evenExtensionIdeal.isProper hM, fun U hU ↦ ?_⟩
    rcases Metric.mem_nhds_iff.mp hU with ⟨ε, hε, hball⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hnM hgt ↦ hball ?_⟩
    have hne : ¬ Even n := hnM
    simp only [y, hne, ↓reduceIte, Metric.mem_ball, Real.dist_eq, sub_zero]
    have hypos : 0 ≤ (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    rw [abs_of_nonneg hypos, div_lt_iff₀ (by positivity)]
    have hlt : 1 / ε < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_of_lt hgt)
      linarith
    have hmul : 1 < ε * ((n : ℝ) + 1) := by
      have := (div_lt_iff₀ hε).mp hlt
      linarith
    linarith
  · rw [iStarTendsto_iff_exists_nth] at hlim
    rcases hlim with ⟨M, _, hMinf, hnth⟩
    rw [Filter.tendsto_atTop'] at hnth
    rcases hnth (Metric.ball a 1) (Metric.ball_mem_nhds a zero_lt_one) with ⟨K, hK⟩
    obtain ⟨B, hB⟩ := exists_nat_gt (|a| + 1)
    let k : ℕ := max K B
    have hball := hK k (le_max_left K B)
    rw [Metric.mem_ball, Real.dist_eq] at hball
    let m : ℕ := Nat.nth (· ∈ M) k
    have hm_ge : k ≤ m := (Nat.nth_strictMono hMinf).id_le k
    have h2m_even : Even (φ m) := even_two.mul_right m
    have hyval : (y ∘ φ) m = (2 : ℝ) ^ (2 * m) := by
      simp [y, φ, h2m_even]
    have hball' : |(2 : ℝ) ^ (2 * m) - a| < 1 := by
      have hb : |(y ∘ φ) m - a| < 1 := hball
      rwa [hyval] at hb
    have hpow : ((2 * m : ℕ) : ℝ) < (2 : ℝ) ^ (2 * m) := by
      exact_mod_cast Nat.lt_two_pow_self
    have hB_le : (B : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by
      have : B ≤ 2 * m := by omega
      exact Nat.cast_le.mpr this
    have habs_le : (2 : ℝ) ^ (2 * m) ≤ |(2 : ℝ) ^ (2 * m) - a| + |a| := by
      calc (2 : ℝ) ^ (2 * m) = |((2 : ℝ) ^ (2 * m) - a) + a| := by
            rw [sub_add_cancel, abs_of_pos (by positivity)]
        _ ≤ |(2 : ℝ) ^ (2 * m) - a| + |a| := abs_add_le _ _
    linarith

/-- Intended-domain joint satisfiability witness verifying that the main hypotheses across
Sections 2–3 are simultaneously inhabited on non-degenerate spaces (`ℝ × ℝ`, compact interval
`Set.Icc (0 : ℝ) 1`, and `Order.Ideal.evenExtensionIdeal`). -/
theorem intended_domain_joint_satisfiability :
    let I := Order.Ideal.evenExtensionIdeal
    let A : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
    let f : ℝ × ℝ → ℝ := fun p ↦ p.1 + p.2
    I.IsDAdmissible ∧
    I.IsProper ∧
    IsSeqIStarCompact I A ∧
    IsSeqIStarContinuous I f ∧
    Bornology.IsBounded (f '' A) := by
  intro I A f
  have hprop := Order.Ideal.isNontrivial_evenExtensionIdeal.isProper
  have hA : IsSeqIStarCompact I A :=
    ((isSeqIStarCompact_iff_isSeqCompact I _).mpr isCompact_Icc.isSeqCompact).prod
      ((isSeqIStarCompact_iff_isSeqCompact I _).mpr isCompact_Icc.isSeqCompact)
  have hf : IsSeqIStarContinuous I f := by
    rw [isSeqIStarContinuous_iff_isIStarContinuous I]
    intro U hU
    rw [isIStarOpen_iff_seqOpen I] at hU ⊢
    intro u a hu hlim
    exact hU (f ∘ u) (f a) hu ((continuous_fst.add continuous_snd).continuousAt.tendsto.comp hlim)
  exact ⟨Order.Ideal.isDAdmissible_evenExtensionIdeal, hprop, hA, hf,
    isBounded_image_of_isSeqIStarContinuous hf hA⟩

end CompactnessPreservationAndSubsequences

end Papers.arxiv_2305_19647
