module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adolfo Ballester-Bolinches, Ramón Esteban-Romero, Maria Ferrara, Vicent Pérez-Calabuig, and
Marco Trombetti, "Central nilpotency of left skew braces and solutions of the Yang–Baxter
equation", arXiv:2310.07474, https://arxiv.org/abs/2310.07474 (Pacific J. Math. 335 (2025), 1,
https://doi.org/10.2140/pjm.2025.335.1). Original paper copyright (c) 2023-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2310_07474.Fitting
public import Papers.arxiv_2310_07474.CentralNilpotency

import Mathlib.SetTheory.Cardinal.EventuallyConst
import Mathlib.GroupTheory.Perm.Sign

/-!
# $B$-Hypercentral Ideals and Local Detection of $B$-Central Nilpotency

First half of the final part of Section 5 (`\label{sec:bnilp}`, L1026–1122) of arXiv:2310.07474:
transfinite upper $B$-central series, $B$-hypercentral ideals (with Erratum 3 counterexample on
the trivial skew left brace over $S_3$), Theorem `\ref{produhypercentral}` (1) with exact ordinal
bound $\beta \alpha + \max\{\alpha, \beta\}$, Theorem L1086 (ascending chief series and unique
maximal $B$-hypercentral ideal), Theorem L1097 (finitely generated hypercentral extensions in
locally centrally nilpotent braces), and Theorem L1109 (local detection of $B$-central nilpotency
and $B$-hypercentrality).

## Formalization Notes

- **Erratum 3** (Definition L1033): L1033 misprints $I_{\alpha+1}/I_\alpha \le \zeta(B/I_\alpha)$
  for $I_{\alpha+1}/I_\alpha \le \zeta(I/I_\alpha)$ (cf. L1063). In the trivial skew left brace
  over $S_3$, the alternating ideal $A_3$ is $B$-centrally nilpotent yet $\zeta(B) = 0$
  (`erratum_bHypercentral_ambient_center_counterexample`).
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2310_07474

open PaperLib SkewLeftBrace PaperLib.SkewLeftBrace

universe u

/-! ### 1. Transfinite Upper $B$-Central Series and $B$-Hypercentral Ideals -/

section TransfiniteBCentral

variable {A B : Type u} [SkewLeftBrace A] [SkewLeftBrace B]

/-- The **transfinite upper $B$-central series** $\zeta_\alpha(I)^B$ of $I \trianglelefteq A$
(L1030). -/
noncomputable def transfiniteUpperBCentral (I : Ideal A) (α : Ordinal.{u}) : Ideal A :=
  Ordinal.limitRecOn α (⊥ : Ideal A) (fun _ K ↦ I ⊓ Ideal.factorCentralizer I K)
    (fun o _ f ↦ sSup {K : Ideal A | ∃ β : Ordinal.{u}, ∃ hβ : β < o, K = f β hβ})

@[simp, grind =]
theorem transfiniteUpperBCentral_zero (I : Ideal A) : transfiniteUpperBCentral I 0 = ⊥ :=
  Ordinal.limitRecOn_zero _ _ _

@[simp, grind =]
theorem transfiniteUpperBCentral_add_one (I : Ideal A) (α : Ordinal.{u}) :
    transfiniteUpperBCentral I (α + 1) =
      I ⊓ Ideal.factorCentralizer I (transfiniteUpperBCentral I α) :=
  Ordinal.limitRecOn_add_one _ _ _ _

/-- Limit recurrence for `transfiniteUpperBCentral`. -/
theorem transfiniteUpperBCentral_limit (I : Ideal A) {o : Ordinal.{u}}
    (ho : Order.IsSuccLimit o) :
    transfiniteUpperBCentral I o =
      sSup {K : Ideal A | ∃ β : Ordinal.{u}, β < o ∧ K = transfiniteUpperBCentral I β} := by
  unfold transfiniteUpperBCentral; rw [Ordinal.limitRecOn_limit _ _ _ _ ho]; congr 1; ext K
  exact ⟨fun ⟨β, hβ, h⟩ ↦ ⟨β, hβ, h⟩, fun ⟨β, hβ, h⟩ ↦ ⟨β, hβ, h⟩⟩

@[simp, grind =]
theorem transfiniteUpperBCentral_natCast (I : Ideal A) (n : ℕ) :
    transfiniteUpperBCentral I (n : Ordinal.{u}) = upperBCentralSeries I n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, transfiniteUpperBCentral_add_one, ih,
      upperBCentralSeries_succ_eq_inf_factorCentralizer]

/-- Every term of `transfiniteUpperBCentral I` is contained in $I$. -/
theorem transfiniteUpperBCentral_le (I : Ideal A) (α : Ordinal.{u}) :
    transfiniteUpperBCentral I α ≤ I :=
  Ordinal.limitRecOn α (motive := fun α ↦ transfiniteUpperBCentral I α ≤ I)
    (by simp) (fun _ _ ↦ by rw [transfiniteUpperBCentral_add_one]; exact inf_le_left)
    (fun _ ho ih ↦ by
      rw [transfiniteUpperBCentral_limit I ho]; exact sSup_le fun _ ⟨β, hβ, h⟩ ↦ h ▸ ih β hβ)

/-- Step inclusion $\zeta_\alpha(I)^B \le \zeta_{\alpha+1}(I)^B$. -/
theorem le_transfiniteUpperBCentral_add_one (I : Ideal A) (α : Ordinal.{u}) :
    transfiniteUpperBCentral I α ≤ transfiniteUpperBCentral I (α + 1) := by
  rw [transfiniteUpperBCentral_add_one]
  exact le_inf (transfiniteUpperBCentral_le I α)
    (Ideal.le_factorCentralizer I (transfiniteUpperBCentral I α))

/-- Monotonicity of `transfiniteUpperBCentral I`. -/
theorem transfiniteUpperBCentral_mono (I : Ideal A) : Monotone (transfiniteUpperBCentral I) :=
  monotone_of_succ_limit (le_transfiniteUpperBCentral_add_one I) fun _ ho β hβ ↦ by
    rw [transfiniteUpperBCentral_limit I ho]; exact le_sSup ⟨β, hβ, rfl⟩

/-- Directed-union membership at a limit ordinal $o$ for `transfiniteUpperBCentral`. -/
theorem mem_transfiniteUpperBCentral_limit_iff {I : Ideal A} {o : Ordinal.{u}}
    (ho : Order.IsSuccLimit o) {x : A} :
    x ∈ transfiniteUpperBCentral I o ↔
      ∃ β : Ordinal.{u}, β < o ∧ x ∈ transfiniteUpperBCentral I β := by
  rw [transfiniteUpperBCentral_limit I ho]
  exact mem_sSup_limit_ideal_iff (transfiniteUpperBCentral_mono I) ho

/-- For $I = \top$, `transfiniteUpperBCentral ⊤` coincides with `transfiniteUpperCentral A`. -/
theorem transfiniteUpperBCentral_top_eq (α : Ordinal.{u}) :
    transfiniteUpperBCentral (⊤ : Ideal A) α = transfiniteUpperCentral A α := by
  refine Ordinal.limitRecOn α
    (motive := fun α ↦ transfiniteUpperBCentral (⊤ : Ideal A) α = transfiniteUpperCentral A α)
    (by simp) (fun β ih ↦ ?_) (fun o ho ih ↦ ?_)
  · rw [transfiniteUpperBCentral_add_one, top_inf_eq, ih]
    refine le_antisymm (fun a ha ↦ ?_) ?_
    · have hmap : (Ideal.factorCentralizer (⊤ : Ideal A) (transfiniteUpperCentral A β)).map
          (Ideal.Quotient.mk_surjective (transfiniteUpperCentral A β)) ≤
          center (A ⧸ (transfiniteUpperCentral A β).toAddSubgroup) :=
        (map_quotient_le_center_iff _ _).mpr (Ideal.idealCommutator_factorCentralizer_le _ _)
      rw [transfiniteUpperCentral_add_one]; exact hmap ⟨a, ha, rfl⟩
    · rw [Ideal.le_factorCentralizer_iff, ← map_quotient_le_center_iff]
      rintro _ ⟨a, ha, rfl⟩; rwa [transfiniteUpperCentral_add_one] at ha
  · rw [transfiniteUpperBCentral_limit _ ho, transfiniteUpperCentral_limit _ ho]
    congr 1; ext K
    exact ⟨fun ⟨β, hβ, h⟩ ↦ ⟨β, hβ, ih β hβ ▸ h⟩, fun ⟨β, hβ, h⟩ ↦ ⟨β, hβ, (ih β hβ).symm ▸ h⟩⟩

private instance instSmallIdealHypercentral : Small.{u} (Ideal A) :=
  small_of_injective (f := fun I : Ideal A ↦ (I : Set A)) SetLike.coe_injective

/-- Stabilization of the transfinite upper $B$-central series of an ideal $I$. -/
theorem exists_transfiniteUpperBCentral_add_one_eq (I : Ideal A) :
    ∃ α : Ordinal.{u}, transfiniteUpperBCentral I (α + 1) = transfiniteUpperBCentral I α := by
  obtain ⟨α, hα⟩ := Filter.eventuallyConst_atTop.mp
    (Ordinal.eventuallyConst_of_monotone (transfiniteUpperBCentral_mono I))
  exact ⟨α, hα (α + 1) (Order.le_succ α)⟩

/-- The **$B$-hypercenter** $\overline{\zeta}(I)^B$ of an ideal $I \trianglelefteq A$. -/
noncomputable def bHypercenter (I : Ideal A) : Ideal A :=
  sSup {K : Ideal A | ∃ α : Ordinal.{u}, K = transfiniteUpperBCentral I α}

theorem bHypercenter_def (I : Ideal A) :
    bHypercenter I = sSup {K : Ideal A | ∃ α : Ordinal.{u}, K = transfiniteUpperBCentral I α} :=
  by rfl

/-- `bHypercenter I ≤ I`. -/
theorem bHypercenter_le (I : Ideal A) : bHypercenter I ≤ I :=
  sSup_le fun _ ⟨α, h⟩ ↦ h ▸ transfiniteUpperBCentral_le I α

/-- `transfiniteUpperBCentral I α ≤ bHypercenter I` for all $\alpha$. -/
theorem transfiniteUpperBCentral_le_bHypercenter (I : Ideal A) (α : Ordinal.{u}) :
    transfiniteUpperBCentral I α ≤ bHypercenter I := le_sSup ⟨α, rfl⟩

/-- `transfiniteUpperBCentral I` reaches `bHypercenter I` at some ordinal $\alpha$. -/
theorem exists_transfiniteUpperBCentral_eq_bHypercenter (I : Ideal A) :
    ∃ α : Ordinal.{u}, transfiniteUpperBCentral I α = bHypercenter I := by
  obtain ⟨α, hα⟩ := exists_transfiniteUpperBCentral_add_one_eq I
  have hconst : ∀ β : Ordinal.{u}, α ≤ β →
      transfiniteUpperBCentral I β = transfiniteUpperBCentral I α := fun β ↦
    Ordinal.limitRecOn β
      (motive := fun β ↦ α ≤ β → transfiniteUpperBCentral I β = transfiniteUpperBCentral I α)
      (fun h ↦ congrArg (transfiniteUpperBCentral I) (le_bot_iff.mp h).symm)
      (fun γ ih hαγ1 ↦ (eq_or_lt_of_le hαγ1).elim (fun h ↦ h ▸ rfl) fun hlt ↦ by
        rw [transfiniteUpperBCentral_add_one, ih (Order.lt_add_one_iff.mp hlt),
          ← transfiniteUpperBCentral_add_one, hα])
      (fun _ ho ih hαo ↦ le_antisymm (by
        rw [transfiniteUpperBCentral_limit I ho]
        exact sSup_le fun _ ⟨β, hβ, hEq⟩ ↦ hEq ▸ (le_total α β).elim (fun h ↦ (ih β hβ h).le)
          fun h ↦ transfiniteUpperBCentral_mono I h) (transfiniteUpperBCentral_mono I hαo))
  exact ⟨α, le_antisymm (transfiniteUpperBCentral_le_bHypercenter I α)
    (sSup_le fun _ ⟨β, hEq⟩ ↦ hEq ▸ (le_total α β).elim (fun h ↦ (hconst β h).le)
      fun h ↦ transfiniteUpperBCentral_mono I h)⟩

/-- Fixed-point property $I \cap \mathrm{C}_A(I / \overline{\zeta}(I)^B) = \overline{\zeta}(I)^B$.
-/
theorem inf_factorCentralizer_bHypercenter (I : Ideal A) :
    I ⊓ Ideal.factorCentralizer I (bHypercenter I) = bHypercenter I := by
  obtain ⟨α, hα⟩ := exists_transfiniteUpperBCentral_eq_bHypercenter I
  rw [← hα, ← transfiniteUpperBCentral_add_one]
  exact le_antisymm (hα ▸ transfiniteUpperBCentral_le_bHypercenter I (α + 1))
    (le_transfiniteUpperBCentral_add_one I α)

/-- A **$B$-hypercentral chain** of length $\mu$ for $I \trianglelefteq A$ (repaired Definition
L1033). -/
def IsBHypercentralChain (I : Ideal A) (μ : Ordinal.{u}) (f : Ordinal.{u} → Ideal A) : Prop :=
  Monotone f ∧ f 0 = ⊥ ∧ f μ = I ∧ (∀ α < μ, idealCommutator (f (α + 1)) I ≤ f α) ∧
    (∀ o ≤ μ, Order.IsSuccLimit o → f o = sSup {K : Ideal A | ∃ β < o, K = f β})

theorem isBHypercentralChain_def (I : Ideal A) (μ : Ordinal.{u}) (f : Ordinal.{u} → Ideal A) :
    IsBHypercentralChain I μ f = (Monotone f ∧ f 0 = ⊥ ∧ f μ = I ∧
      (∀ α < μ, idealCommutator (f (α + 1)) I ≤ f α) ∧
      (∀ o ≤ μ, Order.IsSuccLimit o → f o = sSup {K : Ideal A | ∃ β < o, K = f β})) := by rfl

@[simp, grind =]
theorem isBHypercentralChain_iff {I : Ideal A} {μ : Ordinal.{u}} {f : Ordinal.{u} → Ideal A} :
    IsBHypercentralChain I μ f ↔ Monotone f ∧ f 0 = ⊥ ∧ f μ = I ∧
      (∀ α < μ, idealCommutator (f (α + 1)) I ≤ f α) ∧
      (∀ o ≤ μ, Order.IsSuccLimit o → f o = sSup {K : Ideal A | ∃ β < o, K = f β}) := Iff.rfl

/-- Along any $B$-hypercentral chain for $I$, $f(\alpha) \le \zeta_\alpha(I)^B$. -/
theorem IsBHypercentralChain.le_transfiniteUpperBCentral {I : Ideal A} {μ : Ordinal.{u}}
    {f : Ordinal.{u} → Ideal A} (hf : IsBHypercentralChain I μ f) {α : Ordinal.{u}}
    (hα : α ≤ μ) : f α ≤ transfiniteUpperBCentral I α :=
  Ordinal.limitRecOn α (motive := fun α ↦ α ≤ μ → f α ≤ transfiniteUpperBCentral I α)
    (fun _ ↦ by rw [hf.2.1, transfiniteUpperBCentral_zero])
    (fun β ih hβ1 ↦ by
      have hβ : β < μ := lt_of_lt_of_le (Order.lt_succ β) hβ1
      rw [transfiniteUpperBCentral_add_one]
      exact le_inf (hf.2.2.1 ▸ hf.1 hβ1)
        (Ideal.le_factorCentralizer_iff.mpr ((hf.2.2.2.1 β hβ).trans (ih hβ.le))))
    (fun o ho ih hoμ ↦ by
      rw [hf.2.2.2.2 o hoμ ho, transfiniteUpperBCentral_limit I ho]
      exact sSup_le fun _ ⟨β, hβ, h⟩ ↦ h ▸ (ih β hβ (hβ.le.trans hoμ)).trans (le_sSup ⟨β, hβ, rfl⟩))
    hα

/-- **Definition (L1033, repaired)**: $I \trianglelefteq A$ is **$B$-hypercentral** if it admits a
$B$-hypercentral chain. -/
def IsBHypercentral (I : Ideal A) : Prop :=
  ∃ (μ : Ordinal.{u}) (f : Ordinal.{u} → Ideal A), IsBHypercentralChain I μ f

theorem isBHypercentral_def (I : Ideal A) :
    IsBHypercentral I =
      (∃ (μ : Ordinal.{u}) (f : Ordinal.{u} → Ideal A), IsBHypercentralChain I μ f) := by rfl

@[simp, grind =]
theorem isBHypercentral_iff {I : Ideal A} :
    IsBHypercentral I ↔
      ∃ (μ : Ordinal.{u}) (f : Ordinal.{u} → Ideal A), IsBHypercentralChain I μ f := Iff.rfl

/-- The **$B$-hypercentral length** of $I \trianglelefteq A$ (L1033). -/
noncomputable def bHypercentralLength (I : Ideal A) : Ordinal.{u} :=
  sInf {μ : Ordinal.{u} | ∃ f : Ordinal.{u} → Ideal A, IsBHypercentralChain I μ f}

theorem bHypercentralLength_def (I : Ideal A) :
    bHypercentralLength I =
      sInf {μ : Ordinal.{u} | ∃ f : Ordinal.{u} → Ideal A, IsBHypercentralChain I μ f} := by rfl

/-- $\zeta_\mu(I)^B = I$ iff $I$ admits a $B$-hypercentral chain of length $\mu$. -/
theorem transfiniteUpperBCentral_eq_self_iff_exists_chain (I : Ideal A) (μ : Ordinal.{u}) :
    transfiniteUpperBCentral I μ = I ↔ ∃ f : Ordinal.{u} → Ideal A, IsBHypercentralChain I μ f :=
  ⟨fun hμ ↦ ⟨transfiniteUpperBCentral I, transfiniteUpperBCentral_mono I,
    transfiniteUpperBCentral_zero I, hμ, fun α _ ↦ by
      rw [transfiniteUpperBCentral_add_one]
      exact (idealCommutator_mono inf_le_right le_rfl).trans
        (Ideal.idealCommutator_factorCentralizer_le I (transfiniteUpperBCentral I α)),
    fun _ _ ho ↦ transfiniteUpperBCentral_limit I ho⟩,
   fun ⟨_, hf⟩ ↦ le_antisymm (transfiniteUpperBCentral_le I μ)
     (hf.2.2.1 ▸ hf.le_transfiniteUpperBCentral le_rfl)⟩

/-- Equivalence of chain and transfinite upper $B$-central series definitions (L1030–1033). -/
theorem isBHypercentral_iff_transfiniteUpperBCentral {I : Ideal A} :
    IsBHypercentral I ↔ ∃ μ : Ordinal.{u}, transfiniteUpperBCentral I μ = I :=
  exists_congr fun μ ↦ (transfiniteUpperBCentral_eq_self_iff_exists_chain I μ).symm

/-- `IsBHypercentral I` is equivalent to `bHypercenter I = I`. -/
theorem isBHypercentral_iff_bHypercenter_eq_self {I : Ideal A} :
    IsBHypercentral I ↔ bHypercenter I = I := by
  rw [isBHypercentral_iff_transfiniteUpperBCentral]
  refine ⟨fun ⟨μ, hμ⟩ ↦ ?_, fun hI ↦
    let ⟨α, hα⟩ := exists_transfiniteUpperBCentral_eq_bHypercenter I; ⟨α, hα.trans hI⟩⟩
  have hle := transfiniteUpperBCentral_le_bHypercenter I μ; rw [hμ] at hle
  exact le_antisymm (bHypercenter_le I) hle

/-- `bHypercentralLength I` equals the least $\mu$ with $\zeta_\mu(I)^B = I$. -/
theorem bHypercentralLength_eq_sInf_transfiniteUpperBCentral (I : Ideal A) :
    bHypercentralLength I = sInf {μ : Ordinal.{u} | transfiniteUpperBCentral I μ = I} := by
  rw [bHypercentralLength_def]; congr 1; ext μ
  exact (transfiniteUpperBCentral_eq_self_iff_exists_chain I μ).symm

/-- Attainment: for $B$-hypercentral $I$, $\zeta_{\lambda}(I)^B = I$. -/
theorem transfiniteUpperBCentral_bHypercentralLength_eq_self {I : Ideal A}
    (hI : IsBHypercentral I) : transfiniteUpperBCentral I (bHypercentralLength I) = I := by
  rw [bHypercentralLength_eq_sInf_transfiniteUpperBCentral]
  exact csInf_mem (s := {μ : Ordinal.{u} | transfiniteUpperBCentral I μ = I})
    (isBHypercentral_iff_transfiniteUpperBCentral.mp hI)

/-- Minimality of `bHypercentralLength I`. -/
theorem bHypercentralLength_le_of_chain {I : Ideal A} {μ : Ordinal.{u}}
    {f : Ordinal.{u} → Ideal A} (hf : IsBHypercentralChain I μ f) : bHypercentralLength I ≤ μ :=
  csInf_le' (s := {α : Ordinal.{u} | ∃ g, IsBHypercentralChain I α g}) ⟨f, hf⟩

/-- The bottom ideal $\bot$ is $B$-hypercentral. -/
theorem isBHypercentral_bot : IsBHypercentral (⊥ : Ideal A) :=
  isBHypercentral_iff_transfiniteUpperBCentral.mpr ⟨0, transfiniteUpperBCentral_zero ⊥⟩

/-- **L1038 (1)**: $A$ is hypercentral iff $\top$ is $A$-hypercentral. -/
theorem isBHypercentral_top_iff : IsBHypercentral (⊤ : Ideal A) ↔ IsHypercentral A := by
  rw [isBHypercentral_iff_transfiniteUpperBCentral, isHypercentral_iff_hypercenter_eq_top]
  refine ⟨fun ⟨μ, hμ⟩ ↦ top_le_iff.mp <| by
      rw [transfiniteUpperBCentral_top_eq] at hμ
      exact hμ ▸ transfiniteUpperCentral_le_hypercenter μ,
    fun htop ↦ let ⟨μ, hμ⟩ := exists_transfiniteUpperCentral_eq_hypercenter A
      ⟨μ, (transfiniteUpperBCentral_top_eq μ).trans (hμ.trans htop)⟩⟩

/-- `bHypercentralLength (⊤ : Ideal A) = hypercentralLength A`. -/
theorem bHypercentralLength_top_eq : bHypercentralLength (⊤ : Ideal A) = hypercentralLength A := by
  rw [bHypercentralLength_eq_sInf_transfiniteUpperBCentral,
    hypercentralLength_eq_sInf_transfiniteUpperCentral]
  congr 1; ext μ; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, transfiniteUpperBCentral_top_eq]

/-- **L1038 (2)**: every $B$-centrally nilpotent ideal is $B$-hypercentral of length at most its
$B$-central nilpotency class. -/
theorem IsBCentrallyNilpotent.isBHypercentral {I : Ideal A} (hI : IsBCentrallyNilpotent I) :
    IsBHypercentral I ∧ bHypercentralLength I ≤ (bCentralNilpotencyClass I : Ordinal.{u}) := by
  have hEq : transfiniteUpperBCentral I (bCentralNilpotencyClass I : Ordinal.{u}) = I := by
    rw [transfiniteUpperBCentral_natCast,
      upperBCentralSeries_eq_self_iff_lowerBCentralSeries_eq_bot]
    exact lowerBCentralSeries_bCentralNilpotencyClass_eq_bot hI
  exact ⟨isBHypercentral_iff_transfiniteUpperBCentral.mpr ⟨_, hEq⟩, by
    rw [bHypercentralLength_eq_sInf_transfiniteUpperBCentral]
    exact csInf_le' (s := {μ : Ordinal.{u} | transfiniteUpperBCentral I μ = I}) hEq⟩

/-- Monotonicity of $B$-hypercentrality for subideals. -/
theorem IsBHypercentral.mono {I J : Ideal A} (hJ : IsBHypercentral J) (hIJ : I ≤ J) :
    IsBHypercentral I ∧ bHypercentralLength I ≤ bHypercentralLength J := by
  obtain ⟨f, hmono, h0, hμ, hstep, hlim⟩ :=
    (transfiniteUpperBCentral_eq_self_iff_exists_chain J _).mp
      (transfiniteUpperBCentral_bHypercentralLength_eq_self hJ)
  have hc : IsBHypercentralChain I (bHypercentralLength J) (fun α ↦ f α ⊓ I) :=
    ⟨fun _ _ h ↦ inf_le_inf_right I (hmono h), by dsimp only; rw [h0, bot_inf_eq],
     by dsimp only; rw [hμ, inf_eq_right.mpr hIJ],
     fun α hα ↦ le_inf ((idealCommutator_mono inf_le_left hIJ).trans (hstep α hα))
       ((idealCommutator_le_left _ _).trans inf_le_right),
     fun o hoμ ho ↦ le_antisymm (fun x ⟨hxo, hxI⟩ ↦ by
       obtain ⟨β, hβ, hxβ⟩ := (mem_sSup_limit_ideal_iff hmono ho).mp (hlim o hoμ ho ▸ hxo)
       exact le_sSup (s := {K : Ideal A | ∃ β < o, K = f β ⊓ I}) ⟨β, hβ, rfl⟩ ⟨hxβ, hxI⟩)
       (sSup_le fun _ ⟨β, hβ, h⟩ ↦ h ▸ inf_le_inf_right I (hmono hβ.le))⟩
  exact ⟨⟨_, _, hc⟩, bHypercentralLength_le_of_chain hc⟩

/-- Surjective skew left brace homomorphisms preserve $B$-hypercentrality. -/
theorem IsBHypercentral.map_surjective {I : Ideal A} (hI : IsBHypercentral I)
    {φ : SkewLeftBraceHom A B} (hφ : Function.Surjective φ) :
    IsBHypercentral (I.map hφ) ∧ bHypercentralLength (I.map hφ) ≤ bHypercentralLength I := by
  obtain ⟨f, hmono, h0, hμ, hstep, hlim⟩ :=
    (transfiniteUpperBCentral_eq_self_iff_exists_chain I _).mp
      (transfiniteUpperBCentral_bHypercentralLength_eq_self hI)
  have hc : IsBHypercentralChain (I.map hφ) (bHypercentralLength I) (fun α ↦ (f α).map hφ) :=
    ⟨fun _ _ h _ ⟨a, ha, hEq⟩ ↦ ⟨a, hmono h ha, hEq⟩,
     by ext b; simp only [Ideal.mem_map, h0, Ideal.mem_bot]
        exact ⟨fun ⟨_, ha, hEq⟩ ↦ hEq ▸ ha ▸ φ.map_zero, fun hb ↦ ⟨0, rfl, hb ▸ φ.map_zero⟩⟩,
     by dsimp only; rw [hμ],
     fun α hα ↦ by
       rw [← map_idealCommutator hφ]; rintro _ ⟨a, ha, rfl⟩; exact ⟨a, hstep α hα ha, rfl⟩,
     fun o hoμ ho ↦ le_antisymm (by
       rintro _ ⟨a, ha, rfl⟩
       obtain ⟨β, hβ, haβ⟩ := (mem_sSup_limit_ideal_iff hmono ho).mp (hlim o hoμ ho ▸ ha)
       exact le_sSup (s := {K : Ideal B | ∃ β < o, K = (f β).map hφ}) ⟨β, hβ, rfl⟩ ⟨a, haβ, rfl⟩)
       (sSup_le fun _ ⟨β, hβ, h⟩ ↦ h ▸ fun _ ⟨a, ha, hEq⟩ ↦ ⟨a, hmono hβ.le ha, hEq⟩)⟩
  exact ⟨⟨_, _, hc⟩, bHypercentralLength_le_of_chain hc⟩

/-- Quotient preservation of $B$-hypercentral ideals. -/
theorem IsBHypercentral.map_quotient {I : Ideal A} (hI : IsBHypercentral I) (J : Ideal A) :
    IsBHypercentral (I.map (Ideal.Quotient.mk_surjective J)) ∧
      bHypercentralLength (I.map (Ideal.Quotient.mk_surjective J)) ≤ bHypercentralLength I :=
  hI.map_surjective (Ideal.Quotient.mk_surjective J)

/-- Subbrace intersection preservation of $B$-hypercentral ideals. -/
theorem IsBHypercentral.inf_subbrace {I : Ideal A} (hI : IsBHypercentral I) (S : Subbrace A) :
    IsBHypercentral (I.comap S.subtype) ∧
      bHypercentralLength (I.comap S.subtype) ≤ bHypercentralLength I := by
  obtain ⟨f, hmono, h0, hμ, hstep, hlim⟩ :=
    (transfiniteUpperBCentral_eq_self_iff_exists_chain I _).mp
      (transfiniteUpperBCentral_bHypercentralLength_eq_self hI)
  have hc : IsBHypercentralChain (I.comap S.subtype) (bHypercentralLength I)
      (fun α ↦ (f α).comap S.subtype) :=
    ⟨fun _ _ h _ hx ↦ hmono h hx,
     by ext x
        simp only [Ideal.mem_comap, Subbrace.subtype_apply, h0, Ideal.mem_bot, Subtype.ext_iff]
        rfl,
     by dsimp only; rw [hμ],
     fun α hα ↦ by
       rw [idealCommutator_le_iff, starSubgroup_le_iff, starSubgroup_le_iff, addCommSubgroup_le_iff]
       exact ⟨fun _ hx _ hy ↦ hstep α hα (star_mem_idealCommutator_left hx hy),
         fun _ hy _ hx ↦ hstep α hα (star_mem_idealCommutator_right hx hy),
         fun _ hx _ hy ↦ hstep α hα (addComm_mem_idealCommutator hx hy)⟩,
     fun o hoμ ho ↦ le_antisymm (fun x hx ↦ by
       have hx' : x.1 ∈ sSup {K : Ideal A | ∃ β < o, K = f β} := by rw [← hlim o hoμ ho]; exact hx
       obtain ⟨β, hβ, hxβ⟩ := (mem_sSup_limit_ideal_iff hmono ho).mp hx'
       exact le_sSup (s := {K : Ideal S | ∃ β < o, K = (f β).comap S.subtype}) ⟨β, hβ, rfl⟩ hxβ)
       (sSup_le fun _ ⟨β, hβ, h⟩ ↦ h ▸ fun _ hx ↦ hmono hβ.le hx)⟩
  exact ⟨⟨_, _, hc⟩, bHypercentralLength_le_of_chain hc⟩

/-- Every $B$-hypercentral ideal $I$ is hypercentral as an independent skew left brace. -/
theorem IsBHypercentral.isHypercentral {I : Ideal A} (hI : IsBHypercentral I) :
    IsHypercentral I := by
  have hsub := (hI.inf_subbrace I.toSubbrace).1
  rwa [show I.comap I.toSubbrace.subtype = ⊤ from eq_top_iff.mpr fun x _ ↦ x.2,
    isBHypercentral_top_iff] at hsub

end TransfiniteBCentral

/-! ### 2. Erratum 3 Counterexample (Definition L1033) -/

section Erratum3

/-- **Erratum 3 counterexample (L1033)**: in the trivial skew left brace $B$ over $S_3$, the
alternating ideal $A_3$ is nonzero, abelian, $B$-centrally nilpotent, and $B$-hypercentral, yet
$\zeta(B) = 0$ forbids any ascending chain $0 = I_0 \le \dots \le I_\lambda = A_3$ with
$I_{\alpha+1}/I_\alpha \le \zeta(B/I_\alpha)$. -/
theorem erratum_bHypercentral_ambient_center_counterexample :
    ∃ (B : Type) (_ : SkewLeftBrace B) (I : Ideal B),
      Nontrivial B ∧ I ≠ ⊥ ∧ IsBCentrallyNilpotent I ∧ IsBHypercentral I ∧ center B = ⊥ ∧
        ¬ ∃ (μ : Ordinal.{0}) (f : Ordinal.{0} → Ideal B),
            Monotone f ∧ f 0 = ⊥ ∧ f μ = I ∧
              (∀ α < μ, (f (α + 1)).map (Ideal.Quotient.mk_surjective (f α)) ≤
                center (B ⧸ (f α).toAddSubgroup)) ∧
              (∀ o ≤ μ, Order.IsSuccLimit o → f o = sSup {K : Ideal B | ∃ β < o, K = f β}) := by
  let B := TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3)))
  let A3 : Ideal B :=
    { carrier := {x : B | Equiv.Perm.sign x.toAdd.toMul = 1}
      zero_mem' := by change Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)) = 1; simp
      add_mem' := fun {x y} hx hy ↦ by
        change Equiv.Perm.sign (x.toAdd.toMul * y.toAdd.toMul) = 1; rw [map_mul, hx, hy, mul_one]
      neg_mem' := fun {x} hx ↦ by
        change Equiv.Perm.sign x.toAdd.toMul⁻¹ = 1; rw [map_inv, hx, inv_one]
      mul_mem' := fun {x y} hx hy ↦ by
        change Equiv.Perm.sign (x.toAdd.toMul * y.toAdd.toMul) = 1; rw [map_mul, hx, hy, mul_one]
      inv_mem' := fun {x} hx ↦ by
        change Equiv.Perm.sign x.toAdd.toMul⁻¹ = 1; rw [map_inv, hx, inv_one]
      add_normal' := fun x hx g ↦ by
        change Equiv.Perm.sign (g.toAdd.toMul * x.toAdd.toMul * g.toAdd.toMul⁻¹) = 1
        rw [map_mul, map_mul, map_inv, hx, mul_one, mul_inv_cancel]
      lambda_mem' := fun g x hx ↦ by
        rwa [lambdaFun_apply, TrivialSkewLeftBrace.isTrivial g x, neg_add_cancel_left]
      star_right_mem' := fun x _ g ↦ by
        rw [(isTrivial_iff_star_eq_zero.mp TrivialSkewLeftBrace.isTrivial) x g]
        change Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)) = 1; simp }
  have hA3_ne : A3 ≠ ⊥ := fun hbot ↦ by
    let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    have hx0 : TrivialSkewLeftBrace.ofAdd (Additive.ofMul c) = (0 : B) :=
      Ideal.mem_bot.mp (hbot ▸ (by change Equiv.Perm.sign c = 1; decide))
    exact (by decide : c ≠ 1) (congrArg (fun z : B ↦ z.toAdd.toMul) hx0)
  have hA3_nil : IsBCentrallyNilpotent A3 := isBCentrallyNilpotent_of_isAbelian <| by
    rw [isAbelian_iff, eq_top_iff]; rintro ⟨x, hx⟩ _; rw [mem_center_iff_star_eq_zero]
    have htriv : ∀ a b : B, star a b = 0 :=
      isTrivial_iff_star_eq_zero.mp TrivialSkewLeftBrace.isTrivial
    have hcomm : ∀ a b : Equiv.Perm (Fin 3),
        Equiv.Perm.sign a = 1 → Equiv.Perm.sign b = 1 → a * b * a⁻¹ * b⁻¹ = 1 := by decide
    exact ⟨fun y ↦ Subtype.ext (htriv x y.1), fun y ↦ Subtype.ext (htriv y.1 x), fun y ↦
      Subtype.ext (TrivialSkewLeftBrace.ext (Additive.toMul.injective
        (hcomm x.toAdd.toMul y.1.toAdd.toMul hx y.2)))⟩
  have hZ_bot : center B = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
    have hS3 : ∀ a : Equiv.Perm (Fin 3), (∀ b : Equiv.Perm (Fin 3), a * b = b * a) → a = 1 := by
      decide
    exact Ideal.mem_bot.mpr (TrivialSkewLeftBrace.ext (Additive.toMul.injective <|
      hS3 x.toAdd.toMul fun b ↦ congrArg (fun z : B ↦ z.toAdd.toMul)
        ((mem_center_iff.mp hx).2.1 (TrivialSkewLeftBrace.ofAdd (Additive.ofMul b)))))
  refine ⟨B, inferInstance, A3, inferInstance, hA3_ne, hA3_nil,
    hA3_nil.isBHypercentral.1, hZ_bot, ?_⟩
  rintro ⟨μ, f, _, h0, hμ, hstep, hlim⟩
  let S : Set Ordinal.{0} := {γ : Ordinal.{0} | γ ≤ μ ∧ f γ ≠ ⊥}
  let γ₀ : Ordinal.{0} := sInf S
  have hγ₀_mem : γ₀ ∈ S := csInf_mem (s := S) ⟨μ, le_rfl, hμ.symm ▸ hA3_ne⟩
  rcases ordinal_zero_or_succ_or_limit γ₀ with h0' | ⟨δ, hδ⟩ | hlim'
  · exact hγ₀_mem.2 (h0' ▸ h0)
  · have hδ_lt : δ < γ₀ := hδ ▸ (Order.succ_eq_add_one δ ▸ Order.lt_succ δ)
    have hδ_bot : f δ = ⊥ := by
      by_contra hne; exact hδ_lt.not_ge (csInf_le' (s := S) ⟨hδ_lt.le.trans hγ₀_mem.1, hne⟩)
    have hcom : idealCommutator (f (δ + 1)) ⊤ = ⊥ := by
      rw [← le_bot_iff, ← hδ_bot]
      exact (map_quotient_le_center_iff _ _).mp (hstep δ (lt_of_lt_of_le hδ_lt hγ₀_mem.1))
    have hleZ : f (δ + 1) ≤ center B := fun a ha ↦ mem_center_iff_star_eq_zero.mpr
      ⟨fun b ↦ Ideal.mem_bot.mp (hcom ▸ star_mem_idealCommutator_left ha (Ideal.mem_top b)),
       fun b ↦ Ideal.mem_bot.mp (hcom ▸ star_mem_idealCommutator_right ha (Ideal.mem_top b)),
       fun b ↦ Ideal.mem_bot.mp (hcom ▸ addComm_mem_idealCommutator ha (Ideal.mem_top b))⟩
    exact hγ₀_mem.2 (hδ ▸ le_bot_iff.mp (hZ_bot ▸ hleZ))
  · apply hγ₀_mem.2; rw [hlim γ₀ hγ₀_mem.1 hlim', eq_bot_iff]
    refine sSup_le fun _ ⟨β, hβ, h⟩ ↦ h ▸ ?_
    by_contra hne; exact hβ.not_ge (csInf_le' (s := S) ⟨hβ.le.trans hγ₀_mem.1, fun hb ↦ hne hb.le⟩)

end Erratum3

/-! ### 3. Theorem `\ref{produhypercentral}` (1): Joins of $B$-Hypercentral Ideals -/

section ProduHypercentral

variable {A : Type u} [SkewLeftBrace A]

private lemma isSuccLimit_of_add_eq {a b : Ordinal.{u}} (hb : 0 < b)
    (hlim : Order.IsSuccLimit (a + b)) : Order.IsSuccLimit b := by
  rcases ordinal_zero_or_succ_or_limit b with rfl | ⟨c, rfl⟩ | h
  · exact (lt_irrefl 0 hb).elim
  · rw [← add_assoc] at hlim
    exact (Order.not_isSuccLimit_succ (a + c) (Order.succ_eq_add_one (a + c) ▸ hlim)).elim
  · exact h

private lemma isSuccLimit_of_mul_succ {a b : Ordinal.{u}}
    (hlim : Order.IsSuccLimit (b * (a + 1))) : Order.IsSuccLimit b := by
  rw [_root_.mul_add, mul_one] at hlim
  refine isSuccLimit_of_add_eq ?_ hlim
  by_contra h; rw [not_lt, le_zero_iff] at h; subst h; simp at hlim

private lemma mul_add_lt_mul {a b i j : Ordinal.{u}} (hi : i < a) (hj : j < b) :
    b * i + j < b * a :=
  calc b * i + j < b * i + b := (add_lt_add_iff_left (b * i)).mpr hj
    _ = b * (i + 1) := by rw [_root_.mul_add, mul_one]
    _ ≤ b * a := mul_le_mul_right (Order.add_one_le_of_lt hi) b

private lemma div_lt_of_lt_mul {ξ β α : Ordinal.{u}} (hlt : ξ < β * α) : ξ / β < α :=
  lt_of_not_ge fun h ↦ hlt.not_ge <| (mul_le_mul_right h β).trans <| by
    have hle : β * (ξ / β) ≤ β * (ξ / β) + ξ % β := le_self_add
    rwa [Ordinal.div_add_mod] at hle

/-- **Theorem `\ref{produhypercentral}` (1)** (chain form): if $C$ and $D$ admit $B$-hypercentral
chains of lengths $\alpha$ and $\beta$, then $C + D$ is $B$-hypercentral of length at most
$\beta \alpha + \max\{\alpha, \beta\}$. -/
theorem IsBHypercentralChain.sup {C D : Ideal A} {α β : Ordinal.{u}}
    {f g : Ordinal.{u} → Ideal A}
    (hf : IsBHypercentralChain C α f) (hg : IsBHypercentralChain D β g) :
    IsBHypercentral (C ⊔ D) ∧ bHypercentralLength (C ⊔ D) ≤ β * α + max α β := by
  obtain ⟨hf_mono, hf0, hfα, hf_step, hf_lim⟩ := hf
  obtain ⟨hg_mono, hg0, hgβ, hg_step, hg_lim⟩ := hg
  by_cases hβ0 : β = 0
  · rw [show D = ⊥ from hgβ.symm.trans (hβ0 ▸ hg0), sup_bot_eq, hβ0, MulZeroClass.zero_mul,
      zero_add, max_eq_left zero_le]
    exact ⟨⟨α, f, hf_mono, hf0, hfα, hf_step, hf_lim⟩,
      bHypercentralLength_le_of_chain ⟨hf_mono, hf0, hfα, hf_step, hf_lim⟩⟩
  by_cases hα0 : α = 0
  · rw [show C = ⊥ from hfα.symm.trans (hα0 ▸ hf0), bot_sup_eq, hα0, MulZeroClass.mul_zero,
      zero_add, max_eq_right zero_le]
    exact ⟨⟨β, g, hg_mono, hg0, hgβ, hg_step, hg_lim⟩,
      bHypercentralLength_le_of_chain ⟨hg_mono, hg0, hgβ, hg_step, hg_lim⟩⟩
  have hβ_pos : 0 < β := pos_iff_ne_zero.mpr hβ0
  have hβα_pos : 0 < β * α := mul_pos hβ_pos (pos_iff_ne_zero.mpr hα0)
  let μ : Ordinal.{u} := β * α + max α β
  let h : Ordinal.{u} → Ideal A := fun ξ ↦
    if ξ < β * α then (f (ξ / β) ⊓ D) ⊔ (f (ξ / β + 1) ⊓ g (ξ % β))
    else (C ⊓ D) ⊔ f (min (ξ - β * α) α) ⊔ g (min (ξ - β * α) β)
  have h_p1 : ∀ {ξ}, ξ < β * α →
      h ξ = (f (ξ / β) ⊓ D) ⊔ (f (ξ / β + 1) ⊓ g (ξ % β)) := fun hlt ↦ by simp [h, hlt]
  have h_p2 : ∀ {ξ}, β * α ≤ ξ →
      h ξ = (C ⊓ D) ⊔ f (min (ξ - β * α) α) ⊔ g (min (ξ - β * α) β) :=
    fun hle ↦ by simp [h, not_lt_of_ge hle]
  have h_mono : Monotone h := fun ξ₁ ξ₂ hle ↦ by
    by_cases h1 : ξ₁ < β * α
    · by_cases h2 : ξ₂ < β * α
      · rw [h_p1 h1, h_p1 h2]
        rcases eq_or_lt_of_le (Ordinal.div_le_left hle β) with heq | hlt
        · have hmod : ξ₁ % β ≤ ξ₂ % β := (add_le_add_iff_left (β * (ξ₁ / β))).mp <| by
            rw [Ordinal.div_add_mod, heq, Ordinal.div_add_mod]; exact hle
          rw [heq]; exact sup_le_sup_left (inf_le_inf_left _ (hg_mono hmod)) _
        · exact (sup_le (inf_le_inf_right D (hf_mono hlt.le))
            (inf_le_inf (hf_mono (Order.add_one_le_of_lt hlt))
              (hgβ ▸ hg_mono (Ordinal.mod_lt ξ₁ hβ0).le))).trans le_sup_left
      · rw [h_p1 h1, h_p2 (not_lt.mp h2)]
        exact (sup_le (inf_le_inf_right D (hfα ▸ hf_mono (div_lt_of_lt_mul h1).le))
          (inf_le_inf (hfα ▸ hf_mono (Order.add_one_le_of_lt (div_lt_of_lt_mul h1)))
            (hgβ ▸ hg_mono (Ordinal.mod_lt ξ₁ hβ0).le))).trans (le_sup_left.trans le_sup_left)
    · have h1' : β * α ≤ ξ₁ := not_lt.mp h1
      rw [h_p2 h1', h_p2 (h1'.trans hle)]
      have hsub : ξ₁ - β * α ≤ ξ₂ - β * α := (add_le_add_iff_left (β * α)).mp <| by
        rwa [Ordinal.add_sub_cancel_of_le h1', Ordinal.add_sub_cancel_of_le (h1'.trans hle)]
      exact sup_le_sup (sup_le_sup_left (hf_mono (min_le_min_right α hsub)) _)
        (hg_mono (min_le_min_right β hsub))
  have h0 : h 0 = ⊥ := by
    rw [h_p1 hβα_pos, Ordinal.zero_div, Ordinal.zero_mod, hf0, hg0, bot_inf_eq, inf_bot_eq,
      bot_sup_eq]
  have hμ : h μ = C ⊔ D := by
    rw [h_p2 le_self_add, Ordinal.add_sub_cancel, min_eq_right (le_max_left α β),
      min_eq_right (le_max_right α β), hfα, hgβ]
    exact le_antisymm (sup_le (sup_le (inf_le_left.trans le_sup_left) le_sup_left) le_sup_right)
      (sup_le (le_sup_right.trans le_sup_left) le_sup_right)
  have h_step : ∀ ξ < μ, idealCommutator (h (ξ + 1)) (C ⊔ D) ≤ h ξ := fun ξ _ ↦ by
    by_cases hlt : ξ < β * α
    · set i := ξ / β; set j := ξ % β
      have hi : i < α := div_lt_of_lt_mul hlt; have hj : j < β := Ordinal.mod_lt ξ hβ0
      have hξ_eq : β * i + j = ξ := Ordinal.div_add_mod ξ β
      have hsucc_eq : h (ξ + 1) = (f i ⊓ D) ⊔ (f (i + 1) ⊓ g (j + 1)) := by
        rcases lt_or_eq_of_le (Order.add_one_le_of_lt hj) with hj1_lt | hj1_eq
        · have hξ1_lt : ξ + 1 < β * α := by rw [← hξ_eq, add_assoc]; exact mul_add_lt_mul hi hj1_lt
          rw [h_p1 hξ1_lt,
            show (ξ + 1) / β = i by
              rw [← hξ_eq, add_assoc, Ordinal.mul_add_div _ hβ0,
                Ordinal.div_eq_zero_of_lt hj1_lt, add_zero],
            show (ξ + 1) % β = j + 1 by
              rw [← hξ_eq, add_assoc, Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hj1_lt]]
        · have hξ1_eq : ξ + 1 = β * (i + 1) := by
            rw [← hξ_eq, add_assoc, hj1_eq, _root_.mul_add, mul_one]
          rw [hj1_eq, hgβ, sup_eq_right.mpr (inf_le_inf_right D (hf_mono le_self_add))]
          rcases lt_or_eq_of_le (Order.add_one_le_of_lt hi) with hi1_lt | hi1_eq
          · have hξ1_lt : ξ + 1 < β * α := by
              rw [hξ1_eq]; exact mul_lt_mul_of_pos_left hi1_lt hβ_pos
            rw [h_p1 hξ1_lt, hξ1_eq, Ordinal.mul_div_cancel _ hβ0, Ordinal.mul_mod, hg0,
              inf_bot_eq, sup_bot_eq]
          · have hξ1_top : ξ + 1 = β * α := by rw [hξ1_eq, hi1_eq]
            rw [h_p2 hξ1_top.ge, hξ1_top, Ordinal.sub_self, zero_min, zero_min, hf0, hg0,
              sup_bot_eq, sup_bot_eq, hi1_eq, hfα]
      rw [hsucc_eq, h_p1 hlt, idealCommutator_sup_left]
      refine sup_le ((idealCommutator_le_left _ _).trans le_sup_left) ?_
      rw [idealCommutator_sup_right]
      exact sup_le
        ((le_inf ((idealCommutator_mono inf_le_left le_rfl).trans (hf_step i hi))
          ((idealCommutator_le_left _ _).trans (inf_le_right.trans
            (hgβ ▸ hg_mono (Order.add_one_le_of_lt hj))))).trans le_sup_left)
        ((le_inf ((idealCommutator_le_left _ _).trans inf_le_left)
          ((idealCommutator_mono inf_le_right le_rfl).trans (hg_step j hj))).trans le_sup_right)
    · have hle : β * α ≤ ξ := not_lt.mp hlt
      set γ := ξ - β * α
      have hξ1_sub : ξ + 1 - β * α = γ + 1 := by
        rw [← Ordinal.add_sub_cancel_of_le hle, add_assoc, Ordinal.add_sub_cancel]
      rw [h_p2 (hle.trans le_self_add), h_p2 hle, hξ1_sub, idealCommutator_sup_left,
        idealCommutator_sup_left]
      refine sup_le (sup_le
        ((idealCommutator_le_left _ _).trans (le_sup_left.trans le_sup_left)) ?_) ?_
      · rw [idealCommutator_sup_right]
        refine sup_le ?_ ((le_inf ((idealCommutator_le_left _ _).trans
          (hfα ▸ hf_mono (min_le_right _ _))) (idealCommutator_le_right _ _)).trans
          (le_sup_left.trans le_sup_left))
        rcases lt_or_ge γ α with hγα | hαγ
        · rw [min_eq_left (Order.add_one_le_of_lt hγα), min_eq_left hγα.le]
          exact (hf_step γ hγα).trans (le_sup_right.trans le_sup_left)
        · rw [min_eq_right (hαγ.trans le_self_add), min_eq_right hαγ]
          exact (idealCommutator_le_left _ _).trans (le_sup_right.trans le_sup_left)
      · rw [idealCommutator_sup_right]
        refine sup_le ((le_inf (idealCommutator_le_right _ _)
          ((idealCommutator_le_left _ _).trans (hgβ ▸ hg_mono (min_le_right _ _)))).trans
          (le_sup_left.trans le_sup_left)) ?_
        rcases lt_or_ge γ β with hγβ | hβγ
        · rw [min_eq_left (Order.add_one_le_of_lt hγβ), min_eq_left hγβ.le]
          exact (hg_step γ hγβ).trans le_sup_right
        · rw [min_eq_right (hβγ.trans le_self_add), min_eq_right hβγ]
          exact (idealCommutator_le_left _ _).trans le_sup_right
  have h_lim_mul : ∀ {i : Ordinal.{u}}, i ≤ α → Order.IsSuccLimit (β * i) →
      ∀ x ∈ f i ⊓ D, ∃ δ < β * i, x ∈ h δ := fun {i} hi ho x hx ↦ by
    rcases ordinal_zero_or_succ_or_limit i with rfl | ⟨i', rfl⟩ | hilim
    · simp at ho
    · have hβlim : Order.IsSuccLimit β := isSuccLimit_of_mul_succ ho
      obtain ⟨δ, hδ, hxδ⟩ := (mem_sSup_limit_ideal_iff hg_mono hβlim).mp
        (hg_lim β le_rfl hβlim ▸ (hgβ.symm ▸ hx.2))
      have hξlt : β * i' + δ < β * (i' + 1) := by
        rw [_root_.mul_add, mul_one]; exact (add_lt_add_iff_left _).mpr hδ
      refine ⟨β * i' + δ, hξlt, ?_⟩
      rw [h_p1 (lt_of_lt_of_le hξlt (mul_le_mul_right hi β)), Ordinal.mul_add_div _ hβ0,
        Ordinal.div_eq_zero_of_lt hδ, add_zero, Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hδ]
      exact (le_sup_right : f (i' + 1) ⊓ g δ ≤ _) ⟨hx.1, hxδ⟩
    · obtain ⟨δ, hδ, hxδ⟩ := (mem_sSup_limit_ideal_iff hf_mono hilim).mp (hf_lim i hi hilim ▸ hx.1)
      have hξlt : β * δ < β * i := mul_lt_mul_of_pos_left hδ hβ_pos
      refine ⟨β * δ, hξlt, ?_⟩
      rw [h_p1 (lt_of_lt_of_le hξlt (mul_le_mul_right hi β)), Ordinal.mul_div_cancel _ hβ0]
      exact (le_sup_left : f δ ⊓ D ≤ _) ⟨hxδ, hx.2⟩
  have h_lim : ∀ o ≤ μ, Order.IsSuccLimit o → h o = sSup {K : Ideal A | ∃ δ < o, K = h δ} :=
    fun o _ ho ↦ le_antisymm (fun x hx ↦ by
      rw [mem_sSup_limit_ideal_iff h_mono ho]
      rcases lt_trichotomy o (β * α) with hlt | rfl | hgt
      · rw [h_p1 hlt] at hx
        set i := o / β; set j := o % β
        have hi : i < α := div_lt_of_lt_mul hlt; have hj : j < β := Ordinal.mod_lt o hβ0
        have ho_eq : β * i + j = o := Ordinal.div_add_mod o β
        by_cases hj0 : j = 0
        · rw [hj0, hg0, inf_bot_eq, sup_bot_eq] at hx
          have ho_mul : β * i = o := by rw [← ho_eq, hj0, add_zero]
          exact ho_mul ▸ h_lim_mul hi.le (ho_mul.symm ▸ ho) x hx
        · have hjlim : Order.IsSuccLimit j :=
            isSuccLimit_of_add_eq (pos_iff_ne_zero.mpr hj0) (ho_eq.symm ▸ ho)
          have hx' : x ∈ ((f i ⊓ D : Ideal A) : Set A) + ((f (i + 1) ⊓ g j : Ideal A) : Set A) := by
            rw [← Ideal.coe_sup_add]; exact hx
          obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hx'
          obtain ⟨δ, hδ, hbδ⟩ := (mem_sSup_limit_ideal_iff hg_mono hjlim).mp
            (hg_lim j hj.le hjlim ▸ hb.2)
          have hξlt : β * i + δ < o := by rw [← ho_eq]; exact (add_lt_add_iff_left _).mpr hδ
          refine ⟨β * i + δ, hξlt, ?_⟩
          rw [h_p1 (hξlt.trans hlt), Ordinal.mul_add_div _ hβ0,
            Ordinal.div_eq_zero_of_lt (hδ.trans hj), add_zero, Ordinal.mul_add_mod_self,
            Ordinal.mod_eq_of_lt (hδ.trans hj)]
          exact add_mem ((le_sup_left : f i ⊓ D ≤ _) ha)
            ((le_sup_right : f (i + 1) ⊓ g δ ≤ _) ⟨hb.1, hbδ⟩)
      · rw [h_p2 le_rfl, Ordinal.sub_self, zero_min, zero_min, hf0, hg0, sup_bot_eq,
          sup_bot_eq] at hx
        exact h_lim_mul le_rfl ho x ⟨hfα.symm ▸ hx.1, hx.2⟩
      · rw [h_p2 hgt.le] at hx
        set γ := o - β * α
        have ho_eq : β * α + γ = o := Ordinal.add_sub_cancel_of_le hgt.le
        have hγlim : Order.IsSuccLimit γ := isSuccLimit_of_add_eq (by
          by_contra h0'; rw [not_lt, le_zero_iff] at h0'; rw [h0', add_zero] at ho_eq
          exact hgt.ne ho_eq) (ho_eq.symm ▸ ho)
        have hx1 : x ∈ (((C ⊓ D) ⊔ f (min γ α) : Ideal A) : Set A) +
            ((g (min γ β) : Ideal A) : Set A) := by rw [← Ideal.coe_sup_add]; exact hx
        obtain ⟨ab, hab, c, hc, rfl⟩ := Set.mem_add.mp hx1
        have hab1 : ab ∈ ((C ⊓ D : Ideal A) : Set A) + ((f (min γ α) : Ideal A) : Set A) := by
          rw [← Ideal.coe_sup_add]; exact hab
        obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hab1
        obtain ⟨δ₁, hδ₁, hb₁⟩ : ∃ δ₁ < γ, b ∈ f (min δ₁ α) := by
          rcases le_or_gt γ α with hγα | hαγ
          · rw [min_eq_left hγα] at hb
            obtain ⟨δ₁, hδ₁, hb₁⟩ := (mem_sSup_limit_ideal_iff hf_mono hγlim).mp
              (hf_lim γ hγα hγlim ▸ hb)
            exact ⟨δ₁, hδ₁, by rwa [min_eq_left (hδ₁.le.trans hγα)]⟩
          · rw [min_eq_right hαγ.le] at hb; exact ⟨α, hαγ, by rwa [min_self]⟩
        obtain ⟨δ₂, hδ₂, hc₂⟩ : ∃ δ₂ < γ, c ∈ g (min δ₂ β) := by
          rcases le_or_gt γ β with hγβ | hβγ
          · rw [min_eq_left hγβ] at hc
            obtain ⟨δ₂, hδ₂, hc₂⟩ := (mem_sSup_limit_ideal_iff hg_mono hγlim).mp
              (hg_lim γ hγβ hγlim ▸ hc)
            exact ⟨δ₂, hδ₂, by rwa [min_eq_left (hδ₂.le.trans hγβ)]⟩
          · rw [min_eq_right hβγ.le] at hc; exact ⟨β, hβγ, by rwa [min_self]⟩
        refine ⟨β * α + max δ₁ δ₂, by
            rw [← ho_eq]; exact (add_lt_add_iff_left _).mpr (max_lt hδ₁ hδ₂), ?_⟩
        rw [h_p2 le_self_add, Ordinal.add_sub_cancel]
        exact add_mem (add_mem ((le_sup_left : _ ≤ (C ⊓ D) ⊔ f _ ⊔ g _)
            ((le_sup_left : C ⊓ D ≤ _) ha))
          ((le_sup_left : _ ≤ (C ⊓ D) ⊔ f _ ⊔ g _)
            ((le_sup_right : f _ ≤ _) (hf_mono (min_le_min_right α (le_max_left _ _)) hb₁))))
          ((le_sup_right : g _ ≤ _) (hg_mono (min_le_min_right β (le_max_right _ _)) hc₂)))
      (sSup_le fun _ ⟨δ, hδ, hEq⟩ ↦ hEq ▸ h_mono hδ.le)
  exact ⟨⟨μ, h, h_mono, h0, hμ, h_step, h_lim⟩,
    bHypercentralLength_le_of_chain ⟨h_mono, h0, hμ, h_step, h_lim⟩⟩

/-- **Theorem `\ref{produhypercentral}` (1)**: the join $C + D$ of two $B$-hypercentral ideals is
$B$-hypercentral. -/
theorem IsBHypercentral.sup {C D : Ideal A} (hC : IsBHypercentral C) (hD : IsBHypercentral D) :
    IsBHypercentral (C ⊔ D) := by
  obtain ⟨f, hf⟩ := (transfiniteUpperBCentral_eq_self_iff_exists_chain C _).mp
    (transfiniteUpperBCentral_bHypercentralLength_eq_self hC)
  obtain ⟨g, hg⟩ := (transfiniteUpperBCentral_eq_self_iff_exists_chain D _).mp
    (transfiniteUpperBCentral_bHypercentralLength_eq_self hD)
  exact (hf.sup hg).1

/-- **Theorem `\ref{produhypercentral}` (1)** (ordinal length bound): the $B$-hypercentral length
of $C + D$ is at most $\beta \alpha + \max\{\alpha, \beta\}$. -/
theorem bHypercentralLength_sup_le {C D : Ideal A}
    (hC : IsBHypercentral C) (hD : IsBHypercentral D) :
    bHypercentralLength (C ⊔ D) ≤
      bHypercentralLength D * bHypercentralLength C +
        max (bHypercentralLength C) (bHypercentralLength D) := by
  obtain ⟨f, hf⟩ := (transfiniteUpperBCentral_eq_self_iff_exists_chain C _).mp
    (transfiniteUpperBCentral_bHypercentralLength_eq_self hC)
  obtain ⟨g, hg⟩ := (transfiniteUpperBCentral_eq_self_iff_exists_chain D _).mp
    (transfiniteUpperBCentral_bHypercentralLength_eq_self hD)
  exact (hf.sup hg).2

end ProduHypercentral

/-! ### 4. Theorem (L1086): Ascending Chief Series and Unique Maximal $B$-Hypercentral Ideal -/

section AscendingChiefSeries

variable {A : Type u} [SkewLeftBrace A]

/-- Transfinite analogue of Lemma `\ref{idealcentralizzato}`: every minimal ideal $J$ commutes
with every $B$-hypercentral ideal $K$ ($[J, K]^A = \bot$). -/
theorem idealCommutator_eq_bot_of_isMinimal_of_isBHypercentral {K J : Ideal A}
    (hK : IsBHypercentral K) (hJ : Ideal.IsMinimal J) : idealCommutator J K = ⊥ := by
  rcases hJ.eq_bot_or_eq_self (idealCommutator_le_left J K) with hbot | hself
  · exact hbot
  · exfalso
    obtain ⟨μ, f, hmono, h0, hμ, hstep, hlim⟩ := hK
    let S : Set Ordinal.{u} := {γ : Ordinal.{u} | γ ≤ μ ∧ J ≤ f γ}
    let γ₀ : Ordinal.{u} := sInf S
    have hγ₀_mem : γ₀ ∈ S :=
      csInf_mem (s := S) ⟨μ, le_rfl, hμ.symm ▸ (hself ▸ idealCommutator_le_right J K)⟩
    rcases ordinal_zero_or_succ_or_limit γ₀ with h0' | ⟨δ, hδ⟩ | hlim'
    · exact hJ.ne_bot (le_bot_iff.mp (h0 ▸ h0' ▸ hγ₀_mem.2))
    · have hδ_lt : δ < γ₀ := hδ ▸ (Order.succ_eq_add_one δ ▸ Order.lt_succ δ)
      exact hδ_lt.not_ge (csInf_le' (s := S) ⟨hδ_lt.le.trans hγ₀_mem.1,
        hself ▸ (idealCommutator_mono (hδ ▸ hγ₀_mem.2) le_rfl).trans
          (hstep δ (lt_of_lt_of_le hδ_lt hγ₀_mem.1))⟩)
    · obtain ⟨x, hxJ, hx0⟩ : ∃ x ∈ J, x ≠ 0 := by
        by_contra hall; push Not at hall
        exact hJ.ne_bot (eq_bot_iff.mpr fun x hx ↦ Ideal.mem_bot.mpr (hall x hx))
      obtain ⟨δ, hδ, hxδ⟩ := (mem_sSup_limit_ideal_iff hmono hlim').mp
        (hlim γ₀ hγ₀_mem.1 hlim' ▸ hγ₀_mem.2 hxJ)
      have hinf_ne : J ⊓ f δ ≠ ⊥ := fun hb ↦
        hx0 (Ideal.mem_bot.mp (hb ▸ (⟨hxJ, hxδ⟩ : x ∈ J ⊓ f δ)))
      exact hδ.not_ge (csInf_le' (s := S) ⟨hδ.le.trans hγ₀_mem.1,
        (hJ.eq_bot_or_eq_self inf_le_left).resolve_left hinf_ne ▸ inf_le_right⟩)

/-- **Theorem (L1086–1091)**: if $A$ admits an ascending chief series $I_0 \le \dots \le I_\mu$,
then $M = \bigcap_{\alpha < \mu} \mathrm{C}_A(I_{\alpha+1}/I_\alpha)$ is the unique maximal
$B$-hypercentral ideal of $A$. -/
theorem exists_unique_maximal_isBHypercentral_of_isAscendingChiefSeries {μ : Ordinal.{u}}
    {I : Ordinal.{u} → Ideal A} (hI : IsAscendingChiefSeries A μ I) :
    let M : Ideal A :=
      ⨅ (α : Ordinal.{u}) (_ : α < μ), Ideal.factorCentralizer (I (α + 1)) (I α)
    IsBHypercentral M ∧ ∀ K : Ideal A, IsBHypercentral K → K ≤ M := by
  intro M
  obtain ⟨hmono, h0, hμ, hchief, hlim⟩ := (isAscendingChiefSeries_iff (A := A)).mp hI
  refine ⟨⟨μ, fun α ↦ M ⊓ I α, fun _ _ h ↦ inf_le_inf_left M (hmono h),
    by dsimp only; rw [h0, inf_bot_eq], by dsimp only; rw [hμ, inf_top_eq], fun α hα ↦ ?_,
    fun o hoμ ho ↦ ?_⟩,
    fun K hK ↦ le_iInf fun α ↦ le_iInf fun hα ↦ Ideal.le_factorCentralizer_iff.mpr ?_⟩
  · refine le_inf ((idealCommutator_le_left _ _).trans inf_le_left) ?_
    rw [idealCommutator_symm]
    exact (idealCommutator_mono ((iInf_le _ α).trans (iInf_le _ hα)) inf_le_right).trans
      (Ideal.idealCommutator_factorCentralizer_le (I (α + 1)) (I α))
  · refine le_antisymm (fun x ⟨hxM, hxo⟩ ↦ ?_)
      (sSup_le fun _ ⟨β, hβ, hEq⟩ ↦ hEq ▸ inf_le_inf_left M (hmono hβ.le))
    obtain ⟨β, hβ, hxβ⟩ := (mem_sSup_limit_ideal_iff hmono ho).mp (hlim o hoμ ho ▸ hxo)
    exact le_sSup (s := {K : Ideal A | ∃ β < o, K = M ⊓ I β}) ⟨β, hβ, rfl⟩ ⟨hxM, hxβ⟩
  · have hbot := idealCommutator_eq_bot_of_isMinimal_of_isBHypercentral
      (hK.map_quotient (I α)).1 ((Ideal.isChiefStep_iff_isMinimal_map (hchief α hα).le).mp
        (hchief α hα))
    rw [idealCommutator_symm, ← map_idealCommutator (Ideal.Quotient.mk_surjective (I α))] at hbot
    intro a ha
    have hmem : Ideal.Quotient.mk (I α) a ∈
        (idealCommutator K (I (α + 1))).map (Ideal.Quotient.mk_surjective (I α)) := ⟨a, ha, rfl⟩
    rw [hbot, Ideal.mem_bot] at hmem
    exact (Ideal.Quotient.mk_eq_zero_iff (I α)).mp hmem

end AscendingChiefSeries

/-! ### 5. Theorem (L1097): Finitely Generated Hypercentral Extensions -/

section FGExtension

variable {A : Type u} [SkewLeftBrace A]

/-- **Theorem (L1097–1103)**: let $N$ be a $B$-hypercentral ideal of a locally centrally nilpotent
skew left brace $A$. If $A / N$ is finitely generated, then $A$ is hypercentral. -/
theorem isHypercentral_of_isLocallyCentrallyNilpotent_of_isBHypercentral_of_isFG
    {N : Ideal A} (hA : IsLocallyCentrallyNilpotent A) (hN : IsBHypercentral N)
    (hQ : IsFG (A ⧸ N.toAddSubgroup)) : IsHypercentral A := by
  classical
  by_contra hnot
  let Z : Ideal A := hypercenter A
  have hZ_ne : Z ≠ ⊤ := fun htop ↦ hnot (isHypercentral_iff_hypercenter_eq_top.mpr htop)
  obtain ⟨sQ, hsQ⟩ := isFGSubbrace_iff.mp ((isFG_iff (A ⧸ N.toAddSubgroup)).mp hQ)
  let lift : (A ⧸ N.toAddSubgroup) → A := Function.surjInv (Ideal.Quotient.mk_surjective N)
  let s : Finset A := sQ.image lift
  let T : Subbrace A := Subbrace.closure (s : Set A)
  have hT_map : T.map (Ideal.Quotient.mk N) = ⊤ := by
    rw [map_subbrace_closure]
    have himg : Ideal.Quotient.mk N '' (s : Set A) = (sQ : Set (A ⧸ N.toAddSubgroup)) := by
      ext y; simp only [s, Finset.coe_image, Set.mem_image, Finset.mem_coe]
      refine ⟨fun ⟨_, ⟨y', hy', rfl⟩, hEq⟩ ↦ ?_,
        fun hy ↦ ⟨lift y, ⟨y, hy, rfl⟩, Function.surjInv_eq (Ideal.Quotient.mk_surjective N) y⟩⟩
      rw [Function.surjInv_eq (Ideal.Quotient.mk_surjective N) y'] at hEq; exact hEq ▸ hy'
    rw [himg, hsQ]
  have hdecomp_add : ∀ b : A, ∃ u ∈ N, ∃ t ∈ T, b = u + t := fun b ↦ by
    obtain ⟨t, ht, hEq⟩ := (Subbrace.mem_map).mp (hT_map ▸ Subbrace.mem_top (Ideal.Quotient.mk N b))
    exact ⟨b - t, by rw [← Ideal.Quotient.mk_eq_zero_iff N, (Ideal.Quotient.mk N).map_sub, hEq,
      sub_self], t, ht, by simp⟩
  have hdecomp_mul : ∀ b : A, ∃ u ∈ N, ∃ t ∈ T, b = u * t := fun b ↦ by
    obtain ⟨t, ht, hEq⟩ := (Subbrace.mem_map).mp (hT_map ▸ Subbrace.mem_top (Ideal.Quotient.mk N b))
    exact ⟨b * t⁻¹, by rw [← Ideal.Quotient.mk_eq_one_iff N, (Ideal.Quotient.mk N).map_mul,
      (Ideal.Quotient.mk N).map_inv, hEq, mul_inv_cancel], t, ht, by simp⟩
  have hN_not_le : ¬ (N ≤ Z) := fun hNZ ↦ by
    have : IsCentrallyNilpotent T := (isLocallyCentrallyNilpotent_iff A).mp hA T
      (isFGSubbrace_iff.mpr ⟨s, rfl⟩)
    let φ : SkewLeftBraceHom T (A ⧸ Z.toAddSubgroup) := (Ideal.Quotient.mk Z).comp T.subtype
    have : IsCentrallyNilpotent (A ⧸ Z.toAddSubgroup) := IsCentrallyNilpotent.of_surjective φ <|
      fun q ↦ by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective Z q
        obtain ⟨u, hu, t, ht, rfl⟩ := hdecomp_add b
        refine ⟨⟨t, ht⟩, ?_⟩
        change Ideal.Quotient.mk Z t = Ideal.Quotient.mk Z (u + t)
        rw [(Ideal.Quotient.mk Z).map_add, (Ideal.Quotient.mk_eq_zero_iff Z).mpr (hNZ hu), zero_add]
    have hne := (isCentrallyNilpotent_isHypercentral (A := A ⧸ Z.toAddSubgroup)).inf_center_ne_bot
      (fun hbot ↦ hZ_ne <| eq_top_iff.mpr fun a _ ↦
        (Ideal.Quotient.mk_eq_zero_iff Z).mp (Ideal.mem_bot.mp (hbot ▸ Ideal.mem_top _)))
    rw [top_inf_eq, center_quotient_hypercenter_eq_bot A] at hne; exact hne rfl
  let K : Ideal A := Z ⊓ N
  obtain ⟨μ, f, hmono, h0, hμ, hstep, hlim⟩ := hN
  let S_ord : Set Ordinal.{u} := {γ : Ordinal.{u} | γ ≤ μ ∧ ¬ (f γ ≤ K)}
  let γ₀ : Ordinal.{u} := sInf S_ord
  have hγ₀_mem : γ₀ ∈ S_ord :=
    csInf_mem (s := S_ord) ⟨μ, le_rfl, fun hle ↦ hN_not_le (hμ ▸ hle.trans inf_le_left)⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : Ordinal.{u}, γ₀ = δ + 1 := by
    rcases ordinal_zero_or_succ_or_limit γ₀ with h0' | hsucc | hlim'
    · exact (hγ₀_mem.2 (h0' ▸ h0.symm ▸ bot_le)).elim
    · exact hsucc
    · exfalso; apply hγ₀_mem.2; rw [hlim γ₀ hγ₀_mem.1 hlim']
      refine sSup_le fun _ ⟨β, hβ, hEq⟩ ↦ hEq ▸ ?_
      by_contra hnotle; exact hβ.not_ge (csInf_le' (s := S_ord) ⟨hβ.le.trans hγ₀_mem.1, hnotle⟩)
  have hδ_lt : δ < γ₀ := hδ ▸ (Order.succ_eq_add_one δ ▸ Order.lt_succ δ)
  have hfδ_le : f δ ≤ K := by
    by_contra hnotle; exact hδ_lt.not_ge (csInf_le' (s := S_ord) ⟨hδ_lt.le.trans hγ₀_mem.1, hnotle⟩)
  let J : Ideal A := f (δ + 1) ⊔ K
  have hJ_le_N : J ≤ N := sup_le (hμ ▸ hmono (hδ ▸ hγ₀_mem.1)) inf_le_right
  have hJ_comm : idealCommutator J N ≤ K := by
    rw [idealCommutator_sup_left]
    exact sup_le ((hstep δ (lt_of_lt_of_le hδ_lt hγ₀_mem.1)).trans hfδ_le)
      (idealCommutator_le_left K N)
  obtain ⟨a, haJ, haK⟩ : ∃ a ∈ J, a ∉ K := by
    by_contra hall; push Not at hall
    exact hγ₀_mem.2 (hδ ▸ (le_sup_left : f (δ + 1) ≤ J).trans hall)
  let Q := A ⧸ K.toAddSubgroup; let q : SkewLeftBraceHom A Q := Ideal.Quotient.mk K
  let U' : Subbrace Q := Subbrace.closure (((insert a s).image q : Finset Q) : Set Q)
  have : IsCentrallyNilpotent U' :=
    (isLocallyCentrallyNilpotent_iff Q).mp (hA.quotient K) U' (isFGSubbrace_iff.mpr ⟨_, rfl⟩)
  let J' : Ideal U' := (J.map (Ideal.Quotient.mk_surjective K)).comap U'.subtype
  have hJ'_ne : J' ≠ ⊥ := fun hbot ↦ by
    have haU' : q a ∈ U' := Subbrace.subset_closure
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem q (Finset.mem_insert_self a s)))
    have haJ' : (⟨q a, haU'⟩ : U') ∈ J' := ⟨a, haJ, rfl⟩
    rw [hbot, Ideal.mem_bot] at haJ'
    exact haK ((Ideal.Quotient.mk_eq_zero_iff K).mp (congrArg Subtype.val haJ'))
  obtain ⟨v', hv'_mem, hv'_ne⟩ : ∃ v' ∈ J' ⊓ center U', v' ≠ 0 := by
    by_contra hall; push Not at hall
    exact ((isCentrallyNilpotent_isHypercentral (A := U')).inf_center_ne_bot hJ'_ne)
      (eq_bot_iff.mpr fun x hx ↦ Ideal.mem_bot.mpr (hall x hx))
  obtain ⟨v, hvJ, hqv⟩ := hv'_mem.1
  have hvK : v ∉ K := fun h ↦
    hv'_ne (Subtype.ext (hqv.symm.trans ((Ideal.Quotient.mk_eq_zero_iff K).mpr h)))
  have hT_le_U' : T.map q ≤ U' := by
    rw [map_subbrace_closure]; refine Subbrace.closure_mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem q (Finset.mem_insert_of_mem hx))
  have hv_center_Q : q v ∈ center Q := by
    rw [mem_center_iff]
    have hqv_N : ∀ u ∈ N, lambdaFun (q v) (q u) = q u ∧ q v + q u = q u + q v ∧
        q v * q u = q u * q v := fun u hu ↦ by
      obtain ⟨y, hy, hyEq⟩ := ((map_quotient_le_center_ideal_iff hJ_le_N).mpr hJ_comm) ⟨v, hvJ, rfl⟩
      have hEq : y = ⟨q v, ⟨v, hJ_le_N hvJ, rfl⟩⟩ := Subtype.ext hyEq
      have hc := mem_center_iff.mp (hEq ▸ hy)
      let u' : N.map (Ideal.Quotient.mk_surjective K) := ⟨q u, ⟨u, hu, rfl⟩⟩
      exact ⟨congrArg Subtype.val (hc.1 u'), congrArg Subtype.val (hc.2.1 u'),
        congrArg Subtype.val (hc.2.2 u')⟩
    have hqv_T : ∀ t ∈ T, lambdaFun (q v) (q t) = q t ∧ q v + q t = q t + q v ∧
        q v * q t = q t * q v := fun t ht ↦ by
      have hc := mem_center_iff.mp hv'_mem.2
      let t' : U' := ⟨q t, hT_le_U' ⟨t, ht, rfl⟩⟩
      have hqv' : q v = v'.1 := hqv
      exact ⟨by rw [hqv']; exact congrArg Subtype.val (hc.1 t'),
        by rw [hqv']; exact congrArg Subtype.val (hc.2.1 t'),
        by rw [hqv']; exact congrArg Subtype.val (hc.2.2 t')⟩
    refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective K y
      obtain ⟨u, hu, t, ht, rfl⟩ := hdecomp_add b
      rw [q.map_add, lambdaFun_add, (hqv_N u hu).1, (hqv_T t ht).1]
    · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective K y
      obtain ⟨u, hu, t, ht, rfl⟩ := hdecomp_add b
      rw [q.map_add, ← add_assoc, (hqv_N u hu).2.1, add_assoc, (hqv_T t ht).2.1, ← add_assoc]
    · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective K y
      obtain ⟨u, hu, t, ht, rfl⟩ := hdecomp_mul b
      rw [q.map_mul, ← mul_assoc, (hqv_N u hu).2.2, mul_assoc, (hqv_T t ht).2.2, ← mul_assoc]
  have hv_Z : v ∈ Z := by
    have hqZ : Ideal.Quotient.mk Z v ∈ center (A ⧸ Z.toAddSubgroup) := by
      rw [mem_center_iff_star_eq_zero]
      have hc := mem_center_iff_star_eq_zero.mp hv_center_Q
      have hKZ : K ≤ Z := inf_le_left
      refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_⟩
      · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective Z y
        rw [← (Ideal.Quotient.mk Z).map_star, Ideal.Quotient.mk_eq_zero_iff]
        exact hKZ ((Ideal.Quotient.mk_eq_zero_iff K).mp (by rw [q.map_star]; exact hc.1 (q b)))
      · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective Z y
        rw [← (Ideal.Quotient.mk Z).map_star, Ideal.Quotient.mk_eq_zero_iff]
        exact hKZ ((Ideal.Quotient.mk_eq_zero_iff K).mp (by rw [q.map_star]; exact hc.2.1 (q b)))
      · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective Z y
        rw [← (Ideal.Quotient.mk Z).map_add, ← (Ideal.Quotient.mk Z).map_sub,
          ← (Ideal.Quotient.mk Z).map_sub, Ideal.Quotient.mk_eq_zero_iff]
        exact hKZ ((Ideal.Quotient.mk_eq_zero_iff K).mp
          (by rw [q.map_sub, q.map_sub, q.map_add]; exact hc.2.2 (q b)))
    rw [center_quotient_hypercenter_eq_bot A, Ideal.mem_bot] at hqZ
    exact (Ideal.Quotient.mk_eq_zero_iff Z).mp hqZ
  exact hvK ⟨hv_Z, hJ_le_N hvJ⟩

end FGExtension

/-! ### 6. Theorem (L1109): Local Detection of $B$-Central Nilpotency and $B$-Hypercentrality -/

section LocalDetection

private lemma lowerBCentralSeries_comap_mono {A : Type*} [SkewLeftBrace A] {I : Ideal A}
    {F₁ F₂ : Subbrace A} (hF : F₁ ≤ F₂) (k : ℕ) {a : A} (ha₁ : a ∈ F₁)
    (hmem : (⟨a, ha₁⟩ : F₁) ∈ lowerBCentralSeries (I.comap F₁.subtype) k) :
    (⟨a, hF ha₁⟩ : F₂) ∈ lowerBCentralSeries (I.comap F₂.subtype) k := by
  let ι : SkewLeftBraceHom F₁ F₂ :=
    { toFun := fun y ↦ ⟨y.1, hF y.2⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hle : ∀ n : ℕ, lowerBCentralSeries (I.comap F₁.subtype) n ≤
      (lowerBCentralSeries (I.comap F₂.subtype) n).comap ι := fun n ↦ by
    induction n with
    | zero =>
      intro x hx; rw [lowerBCentralSeries_zero] at hx
      rw [Ideal.mem_comap, lowerBCentralSeries_zero]; exact hx
    | succ n ih =>
      rw [lowerBCentralSeries_succ, idealCommutator_le_iff, starSubgroup_le_iff,
        starSubgroup_le_iff, addCommSubgroup_le_iff]
      refine ⟨fun x hx y hy ↦ ?_, fun y hy x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
      · change ι (star x y) ∈ lowerBCentralSeries (I.comap F₂.subtype) (n + 1)
        rw [ι.map_star, lowerBCentralSeries_succ]
        exact star_mem_idealCommutator_left (ih hx) hy
      · change ι (star y x) ∈ lowerBCentralSeries (I.comap F₂.subtype) (n + 1)
        rw [ι.map_star, lowerBCentralSeries_succ]
        exact star_mem_idealCommutator_right (ih hx) hy
      · change ι (x + y - x - y) ∈ lowerBCentralSeries (I.comap F₂.subtype) (n + 1)
        rw [ι.map_sub, ι.map_sub, ι.map_add, lowerBCentralSeries_succ]
        exact addComm_mem_idealCommutator (ih hx) hy
  exact hle k hmem

private lemma exists_fg_mem_lowerBCentralSeries {A : Type*} [SkewLeftBrace A]
    (I : Ideal A) (k : ℕ) :
    ∀ x ∈ lowerBCentralSeries I k,
      ∃ (F : Subbrace A) (hx : x ∈ F), IsFGSubbrace F ∧
        (⟨x, hx⟩ : F) ∈ lowerBCentralSeries (I.comap F.subtype) k := by
  classical
  have hfg1 : ∀ g : A, IsFGSubbrace (Subbrace.closure ({g} : Set A)) := fun g ↦
    isFGSubbrace_iff.mpr ⟨{g}, by rw [Finset.coe_singleton]⟩
  induction k with
  | zero =>
    intro x hx; rw [lowerBCentralSeries_zero] at hx
    exact ⟨Subbrace.closure ({x} : Set A), Subbrace.subset_closure rfl, hfg1 x, by
      rw [lowerBCentralSeries_zero]; exact hx⟩
  | succ k ih =>
    let P : Ideal A :=
      { carrier := {y : A | ∃ (F : Subbrace A) (hy : y ∈ F), IsFGSubbrace F ∧
          (⟨y, hy⟩ : F) ∈ lowerBCentralSeries (I.comap F.subtype) (k + 1)}
        zero_mem' := ⟨⊥, zero_mem ⊥, isFGSubbrace_iff.mpr
          ⟨∅, le_antisymm (Subbrace.closure_le.mpr (by simp)) bot_le⟩, zero_mem _⟩
        add_mem' := fun ⟨F₁, hy₁, h1, m1⟩ ⟨F₂, hy₂, h2, m2⟩ ↦
          ⟨F₁ ⊔ F₂, add_mem ((le_sup_left : F₁ ≤ _) hy₁) ((le_sup_right : F₂ ≤ _) hy₂), h1.sup h2,
            add_mem (lowerBCentralSeries_comap_mono le_sup_left (k + 1) hy₁ m1)
              (lowerBCentralSeries_comap_mono le_sup_right (k + 1) hy₂ m2)⟩
        neg_mem' := fun ⟨F, hy, h, m⟩ ↦ ⟨F, neg_mem hy, h, neg_mem m⟩
        mul_mem' := fun ⟨F₁, hy₁, h1, m1⟩ ⟨F₂, hy₂, h2, m2⟩ ↦
          ⟨F₁ ⊔ F₂, mul_mem ((le_sup_left : F₁ ≤ _) hy₁) ((le_sup_right : F₂ ≤ _) hy₂), h1.sup h2,
            mul_mem (lowerBCentralSeries_comap_mono le_sup_left (k + 1) hy₁ m1)
              (lowerBCentralSeries_comap_mono le_sup_right (k + 1) hy₂ m2)⟩
        inv_mem' := fun ⟨F, hy, h, m⟩ ↦ ⟨F, inv_mem hy, h, inv_mem m⟩
        add_normal' := fun _ ⟨F, hy, h, m⟩ g ↦
          let G := F ⊔ Subbrace.closure ({g} : Set A)
          have hg : g ∈ G := (le_sup_right : Subbrace.closure ({g} : Set A) ≤ G)
            (Subbrace.subset_closure rfl)
          ⟨G, G.add_mem' (G.add_mem' hg ((le_sup_left : F ≤ G) hy)) (G.neg_mem' hg),
            h.sup (hfg1 g), (lowerBCentralSeries (I.comap G.subtype) (k + 1)).add_conj_mem
              (lowerBCentralSeries_comap_mono le_sup_left (k + 1) hy m) ⟨g, hg⟩⟩
        lambda_mem' := fun g _ ⟨F, hy, h, m⟩ ↦
          let G := F ⊔ Subbrace.closure ({g} : Set A)
          have hg : g ∈ G := (le_sup_right : Subbrace.closure ({g} : Set A) ≤ G)
            (Subbrace.subset_closure rfl)
          ⟨G, G.lambdaFun_mem hg ((le_sup_left : F ≤ G) hy), h.sup (hfg1 g),
            (lowerBCentralSeries (I.comap G.subtype) (k + 1)).lambdaFun_mem ⟨g, hg⟩
              (lowerBCentralSeries_comap_mono le_sup_left (k + 1) hy m)⟩
        star_right_mem' := fun _ ⟨F, hy, h, m⟩ g ↦
          let G := F ⊔ Subbrace.closure ({g} : Set A)
          have hg : g ∈ G := (le_sup_right : Subbrace.closure ({g} : Set A) ≤ G)
            (Subbrace.subset_closure rfl)
          ⟨G, G.star_mem ((le_sup_left : F ≤ G) hy) hg, h.sup (hfg1 g),
            (lowerBCentralSeries (I.comap G.subtype) (k + 1)).star_mem_right
              (lowerBCentralSeries_comap_mono le_sup_left (k + 1) hy m) ⟨g, hg⟩⟩ }
    have hle : lowerBCentralSeries I (k + 1) ≤ P := by
      rw [lowerBCentralSeries_succ, idealCommutator_le_iff, starSubgroup_le_iff,
        starSubgroup_le_iff, addCommSubgroup_le_iff]
      refine ⟨fun u hu v hv ↦ ?_, fun v hv u hu ↦ ?_, fun u hu v hv ↦ ?_⟩
      · obtain ⟨Fu, huF, hFufg, hum⟩ := ih u hu
        let F := Fu ⊔ Subbrace.closure ({v} : Set A)
        have hvF : v ∈ F := (le_sup_right : Subbrace.closure ({v} : Set A) ≤ F)
          (Subbrace.subset_closure rfl)
        exact ⟨F, F.star_mem ((le_sup_left : Fu ≤ F) huF) hvF, hFufg.sup (hfg1 v), by
          rw [lowerBCentralSeries_succ]
          exact star_mem_idealCommutator_left (lowerBCentralSeries_comap_mono le_sup_left k huF hum)
            (show (⟨v, hvF⟩ : F) ∈ I.comap F.subtype from hv)⟩
      · obtain ⟨Fu, huF, hFufg, hum⟩ := ih u hu
        let F := Fu ⊔ Subbrace.closure ({v} : Set A)
        have hvF : v ∈ F := (le_sup_right : Subbrace.closure ({v} : Set A) ≤ F)
          (Subbrace.subset_closure rfl)
        exact ⟨F, F.star_mem hvF ((le_sup_left : Fu ≤ F) huF), hFufg.sup (hfg1 v), by
          rw [lowerBCentralSeries_succ]
          exact star_mem_idealCommutator_right
            (lowerBCentralSeries_comap_mono le_sup_left k huF hum)
            (show (⟨v, hvF⟩ : F) ∈ I.comap F.subtype from hv)⟩
      · obtain ⟨Fu, huF, hFufg, hum⟩ := ih u hu
        let F := Fu ⊔ Subbrace.closure ({v} : Set A)
        have huF' : u ∈ F := (le_sup_left : Fu ≤ F) huF
        have hvF : v ∈ F := (le_sup_right : Subbrace.closure ({v} : Set A) ≤ F)
          (Subbrace.subset_closure rfl)
        exact ⟨F, sub_mem (sub_mem (add_mem huF' hvF) huF') hvF, hFufg.sup (hfg1 v), by
          rw [lowerBCentralSeries_succ]
          exact addComm_mem_idealCommutator (lowerBCentralSeries_comap_mono le_sup_left k huF hum)
            (show (⟨v, hvF⟩ : F) ∈ I.comap F.subtype from hv)⟩
    exact fun x hx ↦ hle hx

/-- **Theorem (L1109) (1)** (`lowerBCentralSeries` form): $\Gamma_{c+1}(I)^A = \bot$ iff
$\Gamma_{c+1}(I \cap F)^F = \bot$ for every finitely generated subbrace $F$ of $A$. -/
theorem lowerBCentralSeries_eq_bot_iff_fg {A : Type*} [SkewLeftBrace A] (I : Ideal A) (c : ℕ) :
    lowerBCentralSeries I c = ⊥ ↔
      ∀ F : Subbrace A, IsFGSubbrace F → lowerBCentralSeries (I.comap F.subtype) c = ⊥ := by
  refine ⟨fun hc F _ ↦ ?_, fun hfg ↦ eq_bot_iff.mpr fun x hx ↦ ?_⟩
  · have hsub := (isBCentrallyNilpotent_iff.mpr ⟨c, hc⟩).inf_subbrace F
    exact le_bot_iff.mp ((lowerBCentralSeries_antitone _ (hsub.2.trans
      (bCentralNilpotencyClass_le_of_eq_bot hc))).trans
      (lowerBCentralSeries_bCentralNilpotencyClass_eq_bot hsub.1).le)
  · obtain ⟨F, _, hFfg, hmem⟩ := exists_fg_mem_lowerBCentralSeries I c x hx
    rw [hfg F hFfg, Ideal.mem_bot] at hmem; exact Ideal.mem_bot.mpr (congrArg Subtype.val hmem)

/-- **Theorem (L1109) (1)**: $I$ is $B$-centrally nilpotent of class $\le c$ iff $I \cap F$ is
$F$-centrally nilpotent of class $\le c$ for every finitely generated subbrace $F$ of $A$. -/
theorem isBCentrallyNilpotent_and_class_le_iff_fg {A : Type*} [SkewLeftBrace A]
    (I : Ideal A) (c : ℕ) :
    (IsBCentrallyNilpotent I ∧ bCentralNilpotencyClass I ≤ c) ↔
      ∀ F : Subbrace A, IsFGSubbrace F →
        IsBCentrallyNilpotent (I.comap F.subtype) ∧
          bCentralNilpotencyClass (I.comap F.subtype) ≤ c := by
  have hL : (IsBCentrallyNilpotent I ∧ bCentralNilpotencyClass I ≤ c) ↔
      lowerBCentralSeries I c = ⊥ :=
    ⟨fun ⟨hI, hle⟩ ↦ le_bot_iff.mp ((lowerBCentralSeries_antitone I hle).trans
        (lowerBCentralSeries_bCentralNilpotencyClass_eq_bot hI).le),
     fun hc ↦ ⟨isBCentrallyNilpotent_iff.mpr ⟨c, hc⟩, bCentralNilpotencyClass_le_of_eq_bot hc⟩⟩
  have hR : ∀ F : Subbrace A,
      (IsBCentrallyNilpotent (I.comap F.subtype) ∧
        bCentralNilpotencyClass (I.comap F.subtype) ≤ c) ↔
        lowerBCentralSeries (I.comap F.subtype) c = ⊥ := fun F ↦
    ⟨fun ⟨hJ, hle⟩ ↦ le_bot_iff.mp ((lowerBCentralSeries_antitone _ hle).trans
        (lowerBCentralSeries_bCentralNilpotencyClass_eq_bot hJ).le),
     fun hc ↦ ⟨isBCentrallyNilpotent_iff.mpr ⟨c, hc⟩, bCentralNilpotencyClass_le_of_eq_bot hc⟩⟩
  rw [hL, lowerBCentralSeries_eq_bot_iff_fg]; exact forall₂_congr fun F _ ↦ (hR F).symm

/-- **Theorem (L1109) (2)**: $I$ is $B$-centrally nilpotent iff $I \cap C$ is $C$-centrally
nilpotent for every countable subbrace $C$ of $A$. -/
theorem isBCentrallyNilpotent_iff_countable {A : Type*} [SkewLeftBrace A] (I : Ideal A) :
    IsBCentrallyNilpotent I ↔
      ∀ C : Subbrace A, Countable C → IsBCentrallyNilpotent (I.comap C.subtype) := by
  classical
  refine ⟨fun hI C _ ↦ (hI.inf_subbrace C).1, fun hcnt ↦ ?_⟩
  by_contra hnot
  have hex : ∀ c : ℕ, ∃ s : Finset A,
      lowerBCentralSeries (I.comap (Subbrace.closure (s : Set A)).subtype) c ≠ ⊥ := fun c ↦ by
    have hnc : lowerBCentralSeries I c ≠ ⊥ := fun hc ↦ hnot (isBCentrallyNilpotent_iff.mpr ⟨c, hc⟩)
    rw [ne_eq, lowerBCentralSeries_eq_bot_iff_fg] at hnc; push Not at hnc
    obtain ⟨F, hFfg, hne⟩ := hnc; obtain ⟨s, rfl⟩ := isFGSubbrace_iff.mp hFfg; exact ⟨s, hne⟩
  choose s hs using hex
  let C : Subbrace A := Subbrace.closure (⋃ c : ℕ, (s c : Set A))
  obtain ⟨d, hd⟩ := isBCentrallyNilpotent_iff.mp (hcnt C (Set.countable_coe_iff.mpr
    (countable_subbrace_closure (Set.countable_iUnion fun c ↦ (s c).countable_toSet))))
  apply hs d; refine eq_bot_iff.mpr fun x hx ↦ ?_
  have hxC := lowerBCentralSeries_comap_mono
    (Subbrace.closure_mono (Set.subset_iUnion (fun c ↦ (s c : Set A)) d)) d x.2 hx
  rw [hd, Ideal.mem_bot] at hxC
  have hx0 : x.1 = 0 := congrArg (fun z : C ↦ z.1) hxC
  exact Ideal.mem_bot.mpr (Subtype.ext hx0)

private def bCommOp {A : Type*} [SkewLeftBrace A] : Fin 3 → A → A → A
  | ⟨0, _⟩, u, v => star u v
  | ⟨1, _⟩, u, v => star v u
  | ⟨2, _⟩, u, v => u + v - u - v

private lemma bCommOp_subtype {A : Type*} [SkewLeftBrace A] (S : Subbrace A) (op : Fin 3)
    (u v : S) : (bCommOp op u v).1 = bCommOp op u.1 v.1 := by
  fin_cases op <;> rfl

private lemma bCommOp_mem_idealCommutator {A : Type*} [SkewLeftBrace A] {K J : Ideal A}
    (op : Fin 3) {u v : A} (hu : u ∈ K) (hv : v ∈ J) :
    bCommOp op u v ∈ idealCommutator K J := by
  fin_cases op
  · exact star_mem_idealCommutator_left hu hv
  · exact star_mem_idealCommutator_right hu hv
  · exact addComm_mem_idealCommutator hu hv

/-- **Theorem (L1109) (3)**: $I$ is $B$-hypercentral iff $I \cap C$ is $C$-hypercentral for every
countable subbrace $C$ of $A$. -/
theorem isBHypercentral_iff_countable {A : Type u} [SkewLeftBrace A] (I : Ideal A) :
    IsBHypercentral I ↔
      ∀ C : Subbrace A, Countable C → IsBHypercentral (I.comap C.subtype) := by
  classical
  refine ⟨fun hI C _ ↦ (hI.inf_subbrace C).1, fun hcnt ↦ ?_⟩
  by_contra hnot
  let H : Ideal A := bHypercenter I
  have hH_lt : H < I := lt_of_le_of_ne (bHypercenter_le I) fun hEq ↦
    hnot (isBHypercentral_iff_bHypercenter_eq_self.mpr hEq)
  let Q : Type u := A ⧸ H.toAddSubgroup; let q : SkewLeftBraceHom A Q := Ideal.Quotient.mk H
  have hq_surj : Function.Surjective q := Ideal.Quotient.mk_surjective H
  let Iq : Ideal Q := I.map hq_surj
  have hIq_ne : Iq ≠ ⊥ := fun hbot ↦ hH_lt.not_ge fun a ha ↦
    (Ideal.Quotient.mk_eq_zero_iff H).mp (Ideal.mem_bot.mp (hbot ▸ (⟨a, ha, rfl⟩ : q a ∈ Iq)))
  have hIq_inf : Iq ⊓ Ideal.centralizer Iq = ⊥ := eq_bot_iff.mpr fun y ⟨hyI, hyC⟩ ↦ by
    rw [← Ideal.factorCentralizer_quotient] at hyC
    obtain ⟨a, haI, rfl⟩ := hyI; obtain ⟨b, hbC, hEq⟩ := hyC
    have haC : a ∈ Ideal.factorCentralizer I H :=
      (by simp only [add_neg_cancel_left] : a = b + (-b + a)) ▸ add_mem hbC
        (Ideal.le_factorCentralizer I H (QuotientAddGroup.leftRel_apply.mp (Quotient.exact' hEq)))
    have haH : a ∈ bHypercenter I := by
      rw [← inf_factorCentralizer_bHypercenter I]; exact ⟨haI, haC⟩
    exact Ideal.mem_bot.mpr ((Ideal.Quotient.mk_eq_zero_iff H).mpr haH)
  have hstep : ∀ u ∈ Iq, u ≠ 0 →
      ∃ (w b : Q) (op : Fin 3) (s : Finset Q) (hwF : w ∈ Subbrace.closure (s : Set Q)),
        b ∈ Iq ∧ u ∈ Subbrace.closure (s : Set Q) ∧
          (⟨w, hwF⟩ : Subbrace.closure (s : Set Q)) ∈
            Ideal.closure ({z : Subbrace.closure (s : Set Q) | z.1 = u} : Set _) ∧
          bCommOp op w b ≠ 0 ∧ bCommOp op w b ∈ Iq := fun u hu hu0 ↦ by
    have hcomm_ne : idealCommutator (Ideal.closure ({u} : Set Q)) Iq ≠ ⊥ := fun hbot ↦ by
      have hu_inf : u ∈ Iq ⊓ Ideal.centralizer Iq :=
        ⟨hu, (Ideal.le_centralizer_iff.mpr hbot) (Ideal.subset_closure rfl)⟩
      rw [hIq_inf, Ideal.mem_bot] at hu_inf; exact hu0 hu_inf
    have hnot_all : ¬ ∀ w ∈ Ideal.closure ({u} : Set Q), ∀ b ∈ Iq,
        ∀ op : Fin 3, bCommOp op w b = 0 := fun hall ↦ hcomm_ne <| by
      rw [eq_bot_iff, idealCommutator_le_iff, starSubgroup_le_iff, starSubgroup_le_iff,
        addCommSubgroup_le_iff]
      exact ⟨fun w hw b hb ↦ Ideal.mem_bot.mpr (hall w hw b hb 0),
        fun b hb w hw ↦ Ideal.mem_bot.mpr (hall w hw b hb 1),
        fun w hw b hb ↦ Ideal.mem_bot.mpr (hall w hw b hb 2)⟩
    push Not at hnot_all; obtain ⟨w, hw, b, hb, op, hne⟩ := hnot_all
    obtain ⟨t, F₀, hw₀, ht_sub, _, hF₀fg, hw_cl⟩ := mem_ideal_closure_iff_exists_fg hw
    obtain ⟨s₀, rfl⟩ := isFGSubbrace_iff.mp hF₀fg
    let s : Finset Q := insert u s₀
    have hF₀_le : Subbrace.closure (s₀ : Set Q) ≤ Subbrace.closure (s : Set Q) :=
      Subbrace.closure_mono (Finset.coe_subset.mpr (Finset.subset_insert u s₀))
    let ι : SkewLeftBraceHom (Subbrace.closure (s₀ : Set Q)) (Subbrace.closure (s : Set Q)) :=
      { toFun := fun z ↦ ⟨z.1, hF₀_le z.2⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
        map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    refine ⟨w, b, op, s, hF₀_le hw₀, hb,
      Subbrace.subset_closure (Finset.mem_coe.mpr (Finset.mem_insert_self u s₀)), ?_, hne,
      idealCommutator_le_right _ _ (bCommOp_mem_idealCommutator op hw hb)⟩
    exact (Ideal.closure_le.mpr fun z hz ↦
      Ideal.subset_closure (Set.mem_singleton_iff.mp (ht_sub hz)) :
      Ideal.closure ({z : Subbrace.closure (s₀ : Set Q) | z.1 ∈ t} : Set _) ≤
        (Ideal.closure ({z : Subbrace.closure (s : Set Q) | z.1 = u} : Set _)).comap ι) hw_cl
  obtain ⟨u₀, hu₀, hu₀_ne⟩ : ∃ u ∈ Iq, u ≠ 0 := by
    by_contra hall; push Not at hall
    exact hIq_ne (eq_bot_iff.mpr fun x hx ↦ Ideal.mem_bot.mpr (hall x hx))
  let UType := {u : Q // u ∈ Iq ∧ u ≠ 0}
  let nextData (u : UType) := hstep u.1 u.2.1 u.2.2
  let uSeq : ℕ → UType := Nat.rec ⟨u₀, hu₀, hu₀_ne⟩ fun _ u ↦
    let h := nextData u; let w := h.choose; let b := h.choose_spec.choose
    let op := h.choose_spec.choose_spec.choose
    let hr := h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    ⟨bCommOp op w b, hr.2.2.2.2, hr.2.2.2.1⟩
  let wSeq (n : ℕ) : Q := (nextData (uSeq n)).choose
  let bSeq (n : ℕ) : Q := (nextData (uSeq n)).choose_spec.choose
  let opSeq (n : ℕ) : Fin 3 := (nextData (uSeq n)).choose_spec.choose_spec.choose
  let sSeq (n : ℕ) : Finset Q := (nextData (uSeq n)).choose_spec.choose_spec.choose_spec.choose
  have hnext (n : ℕ) :
      (wSeq n ∈ Subbrace.closure (sSeq n : Set Q)) ∧ bSeq n ∈ Iq ∧
      (∀ hw : wSeq n ∈ Subbrace.closure (sSeq n : Set Q),
        (⟨wSeq n, hw⟩ : Subbrace.closure (sSeq n : Set Q)) ∈
          Ideal.closure ({z : Subbrace.closure (sSeq n : Set Q) | z.1 = (uSeq n).1} : Set _)) ∧
      (uSeq (n + 1)).1 = bCommOp (opSeq n) (wSeq n) (bSeq n) := by
    have h := (nextData (uSeq n)).choose_spec.choose_spec.choose_spec.choose_spec
    exact ⟨h.choose, h.choose_spec.1, fun _ ↦ h.choose_spec.2.2.1, rfl⟩
  let Y : Set Q := Set.range (fun n ↦ (uSeq n).1) ∪ Set.range bSeq ∪ ⋃ n : ℕ, (sSeq n : Set Q)
  have hY_cnt : Y.Countable := ((Set.countable_range _).union (Set.countable_range _)).union
    (Set.countable_iUnion fun n ↦ (sSeq n).countable_toSet)
  let lift : Q → A := fun y ↦ if hy : y ∈ Iq then hy.choose else Function.surjInv hq_surj y
  have hlift_eq : ∀ y : Q, q (lift y) = y := fun y ↦ by
    dsimp only [lift]; split_ifs with hy
    · exact hy.choose_spec.2
    · exact Function.surjInv_eq hq_surj y
  have hlift_I : ∀ {y : Q}, y ∈ Iq → lift y ∈ I := fun {y} hy ↦ by
    dsimp only [lift]; rw [dite_eq_left hy]; exact hy.choose_spec.1
  let C : Subbrace A := Subbrace.closure (lift '' Y)
  have hC_hyp : IsBHypercentral (I.comap C.subtype) :=
    hcnt C (Set.countable_coe_iff.mpr (countable_subbrace_closure (hY_cnt.image lift)))
  let S : Subbrace Q := Subbrace.closure Y
  have hC_map : C.map q = S := by
    rw [map_subbrace_closure]; congr 1; ext y; simp only [Set.mem_image]
    exact ⟨fun ⟨_, ⟨y', hy', rfl⟩, hEq⟩ ↦ hEq ▸ (hlift_eq y').symm ▸ hy',
      fun hy ↦ ⟨lift y, ⟨y, hy, rfl⟩, hlift_eq y⟩⟩
  let φ : SkewLeftBraceHom C S :=
    { toFun := fun x ↦ ⟨q x.1, hC_map ▸ ⟨x.1, x.2, rfl⟩⟩
      map_zero' := Subtype.ext q.map_zero, map_add' := fun x y ↦ Subtype.ext (q.map_add x.1 y.1)
      map_one' := Subtype.ext q.map_one, map_mul' := fun x y ↦ Subtype.ext (q.map_mul x.1 y.1) }
  have hφ_surj : Function.Surjective φ := fun ⟨y, hy⟩ ↦ by
    obtain ⟨x, hx, rfl⟩ := (Subbrace.mem_map).mp (hC_map.symm ▸ hy); exact ⟨⟨x, hx⟩, rfl⟩
  let JS : Ideal S := (I.comap C.subtype).map hφ_surj
  have hJS_hyp : IsBHypercentral JS := (hC_hyp.map_surjective hφ_surj).1
  have huS : ∀ n, (uSeq n).1 ∈ S := fun n ↦ Subbrace.subset_closure (Or.inl (Or.inl ⟨n, rfl⟩))
  have hbS : ∀ n, bSeq n ∈ S := fun n ↦ Subbrace.subset_closure (Or.inl (Or.inr ⟨n, rfl⟩))
  have hsS : ∀ n, Subbrace.closure (sSeq n : Set Q) ≤ S := fun n ↦
    Subbrace.closure_mono fun y hy ↦ Or.inr (Set.mem_iUnion.mpr ⟨n, hy⟩)
  let uS (n : ℕ) : S := ⟨(uSeq n).1, huS n⟩
  have huJS : ∀ n, uS n ∈ JS := fun n ↦
    ⟨⟨lift (uSeq n).1, Subbrace.subset_closure ⟨(uSeq n).1, Or.inl (Or.inl ⟨n, rfl⟩), rfl⟩⟩,
      hlift_I (uSeq n).2.1, Subtype.ext (hlift_eq _)⟩
  have hbJS : ∀ n, (⟨bSeq n, hbS n⟩ : S) ∈ JS := fun n ↦
    ⟨⟨lift (bSeq n), Subbrace.subset_closure ⟨bSeq n, Or.inl (Or.inr ⟨n, rfl⟩), rfl⟩⟩,
      hlift_I (hnext n).2.1, Subtype.ext (hlift_eq _)⟩
  have hne_ord : ∀ n, {β : Ordinal.{u} | uS n ∈ transfiniteUpperBCentral JS β}.Nonempty :=
    fun n ↦ by
      obtain ⟨μ, hμ⟩ := isBHypercentral_iff_transfiniteUpperBCentral.mp hJS_hyp
      exact ⟨μ, by change uS n ∈ transfiniteUpperBCentral JS μ; rw [hμ]; exact huJS n⟩
  let α : ℕ → Ordinal.{u} := fun n ↦ sInf {β : Ordinal.{u} | uS n ∈ transfiniteUpperBCentral JS β}
  have hdec : ∀ n : ℕ, α (n + 1) < α n := fun n ↦ by
    have hmem : uS n ∈ transfiniteUpperBCentral JS (α n) := csInf_mem (hne_ord n)
    rcases ordinal_zero_or_succ_or_limit (α n) with h0 | ⟨δ, hδ⟩ | hlim
    · rw [h0, transfiniteUpperBCentral_zero, Ideal.mem_bot] at hmem
      exact ((uSeq n).2.2 (congrArg Subtype.val hmem)).elim
    · rw [hδ] at hmem
      have hw_mem : (⟨wSeq n, hsS n (hnext n).1⟩ : S) ∈ transfiniteUpperBCentral JS (δ + 1) := by
        let ι : SkewLeftBraceHom (Subbrace.closure (sSeq n : Set Q)) S :=
          { toFun := fun z ↦ ⟨z.1, hsS n z.2⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
            map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
        exact (Ideal.closure_le.mpr fun z hz ↦ by
          change ι z ∈ transfiniteUpperBCentral JS (δ + 1)
          rw [show ι z = uS n from Subtype.ext hz]; exact hmem :
          Ideal.closure ({z : Subbrace.closure (sSeq n : Set Q) | z.1 = (uSeq n).1} : Set _) ≤
            (transfiniteUpperBCentral JS (δ + 1)).comap ι) ((hnext n).2.2.1 (hnext n).1)
      have hcomm_le : idealCommutator (transfiniteUpperBCentral JS (δ + 1)) JS ≤
          transfiniteUpperBCentral JS δ := by
        rw [transfiniteUpperBCentral_add_one]
        exact (idealCommutator_mono inf_le_right le_rfl).trans
          (Ideal.idealCommutator_factorCentralizer_le JS (transfiniteUpperBCentral JS δ))
      have hnext_eq : uS (n + 1) =
          bCommOp (opSeq n) ⟨wSeq n, hsS n (hnext n).1⟩ ⟨bSeq n, hbS n⟩ :=
        Subtype.ext ((hnext n).2.2.2.trans
          (bCommOp_subtype S (opSeq n) ⟨wSeq n, hsS n (hnext n).1⟩ ⟨bSeq n, hbS n⟩).symm)
      have hle : α (n + 1) ≤ δ := csInf_le'
        (s := {β : Ordinal.{u} | uS (n + 1) ∈ transfiniteUpperBCentral JS β})
        (hnext_eq ▸ hcomm_le (bCommOp_mem_idealCommutator (opSeq n) hw_mem (hbJS n)))
      exact lt_of_le_of_lt hle (hδ ▸ (Order.succ_eq_add_one δ ▸ Order.lt_succ δ))
    · obtain ⟨β, hβ, hmemβ⟩ := (mem_transfiniteUpperBCentral_limit_iff hlim).mp hmem
      exact (hβ.not_ge (csInf_le'
        (s := {γ : Ordinal.{u} | uS n ∈ transfiniteUpperBCentral JS γ}) hmemβ)).elim
  obtain ⟨n, hn⟩ := csInf_mem (Set.range_nonempty α)
  exact (hdec n).not_ge (hn ▸ csInf_le' (s := Set.range α) ⟨n + 1, rfl⟩)

end LocalDetection

end Papers.arxiv_2310_07474
