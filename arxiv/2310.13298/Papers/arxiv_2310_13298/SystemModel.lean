module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Abolpour, MohammadJavad Salehi, Antti
   Tölli, "Cache-Aided Communications in MISO Networks with Dynamic User Behavior",
   arXiv:2310.13298 (v2), https://arxiv.org/abs/2310.13298. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Powerset

/-!
# System Model, Shared-Cache Placement, and Resource Allocation Parameters

This module formalizes the system model, shared-cache placement phase, physical-layer MISO downlink
received signal model, resource allocation parameters, and parameter feasibility conditions for
cache-aided multi-input single-output (MISO) networks with dynamic user behavior under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2310.13298».oneMod`: 1-indexed modular residue operator mapping into
  $\{1, \dots, c\}$ with $c \bmod c = c$ and $(d + c) \bmod c = d \bmod c$.
* `Papers.«arxiv-2310.13298».circularShiftFin`: circular window shift permutation on `Fin δ`.
* `Papers.«arxiv-2310.13298».miniFileIndices`, `Papers.«arxiv-2310.13298».profileCacheIndices`,
  `Papers.«arxiv-2310.13298».uncachedMiniFileIndices`,
  `Papers.«arxiv-2310.13298».libraryProfileCache`: shared-cache placement subpacketization sets and
  profile cache contents $\mathcal{Z}_p$.
* `Papers.«arxiv-2310.13298».card_profileCacheIndices`,
  `Papers.«arxiv-2310.13298».card_uncachedMiniFileIndices`,
  `Papers.«arxiv-2310.13298».profile_cache_ratio_eq`,
  `Papers.«arxiv-2310.13298».uncached_card_eq_one_sub_gamma`: exact combinatorial counts and cache
  ratio identities $\gamma = \bar{t} / P$.
* `Papers.«arxiv-2310.13298».misoReceivedSignal`,
  `Papers.«arxiv-2310.13298».misoReceivedSignal_superposition`,
  `Papers.«arxiv-2310.13298».misoReceivedSignal_cache_and_zf_cancel`: complex MISO baseband signal
  model $y_k = \mathbf{h}_k^{\mathrm{H}} \mathbf{x} + n_k$ on `EuclideanSpace ℂ (Fin L)` and joint
  cache-aided plus zero-forcing interference cancellation.
* `Papers.«arxiv-2310.13298».profileUsers`, `Papers.«arxiv-2310.13298».totalActiveUsers`,
  `Papers.«arxiv-2310.13298».ccProfileLength`, `Papers.«arxiv-2310.13298».ucProfileLength`,
  `Papers.«arxiv-2310.13298».ccUsersCount`, `Papers.«arxiv-2310.13298».ucUsersCount`,
  `Papers.«arxiv-2310.13298».windowCountA`, `Papers.«arxiv-2310.13298».activeWindowCountA`,
  `Papers.«arxiv-2310.13298».subpacketsPerMiniFileA`, `Papers.«arxiv-2310.13298».nu1`,
  `Papers.«arxiv-2310.13298».nu2`, `Papers.«arxiv-2310.13298».thetaB`,
  `Papers.«arxiv-2310.13298».subpacketsPerMiniFileB`, `Papers.«arxiv-2310.13298».ceilDiv`:
  coded-caching and unicast user partitioning and delivery design parameters.
* `Papers.«arxiv-2310.13298».remark_conditions_Q_upper_of_interference`,
  `Papers.«arxiv-2310.13298».remark_conditions_beta_le_min`: derivations of the parameter
  constraints $\bar{t} + 1 \le Q \le \bar{t} + \lceil \alpha / \beta \rceil$ and
  $\beta \le \min(\alpha, \hat{\eta})$.

## Source correspondence

* Notation (1-indexed modulo operator `%` and circular shifts): `oneMod`, `oneMod_self`,
  `oneMod_add_right`, `circularShiftFin`, `circularShift_val_injective`,
  `card_image_circularShift`, `card_image_circularShift_range`, `card_image_oneMod_shift_Icc`.
* Section II (`\label{section: system model}`): `miniFileIndices`, `profileCacheIndices`,
  `uncachedMiniFileIndices`, `libraryProfileCache`, `profile_cache_ratio_eq`.
* Equation (1) (`\label{eq: Yk system}`): `misoReceivedSignal`,
  `misoReceivedSignal_superposition`, `misoReceivedSignal_cache_and_zf_cancel`.
* Figure 1 (`\label{fig: system}`) & Figure 2 (`\label{fig:system}`): `fig1ProfileAssign`,
  `fig1_profile_counts`, `fig2ProfileLengths`, `fig2_system_verification`.
* Section III (`\label{section: data delivery}`) & Table I (`\label{table: Parameters}`):
  `profileUsers`, `totalActiveUsers`, `ccProfileLength`, `ucProfileLength`, `ccUsersCount`,
  `ucUsersCount`, `windowCountA`, `activeWindowCountA`, `subpacketsPerMiniFileA`, `nu1`, `nu2`,
  `thetaB`, `subpacketsPerMiniFileB`, `ceilDiv`.
* Remark 1 (`\label{rem: conditions}`) & Appendix A (`\label{apx: proof conditions}`):
  `Remark1Conditions`, `remark_conditions_Q_upper_of_interference`,
  `remark_conditions_beta_le_min`, `remark_conditions_regime1`, `remark_conditions_regime2`.
-/

@[expose] public section

namespace Papers.arxiv_2310_13298

/-! ### 1-Indexed Modular Arithmetic -/

/-- The 1-indexed modulo operator mapping a positive integer $d$ into $\{1, \dots, c\}$ when
$c > 0$, satisfying $c \bmod_1 c = c$ and $(d + c) \bmod_1 c = d \bmod_1 c$, and returning $0$ when
$c = 0$. -/
def oneMod (d c : ℕ) : ℕ :=
  if c = 0 then 0 else ((d - 1) % c) + 1

/-- Definitional unfolding of `oneMod`. -/
lemma oneMod_def (d c : ℕ) : oneMod d c = if c = 0 then 0 else ((d - 1) % c) + 1 := rfl

/-- When the modulus $c$ is positive, `oneMod d c` equals $((d - 1) \bmod c) + 1$. -/
lemma oneMod_eq_of_pos {c : ℕ} (hc : 0 < c) (d : ℕ) :
    oneMod d c = ((d - 1) % c) + 1 := by
  simp [oneMod, Nat.ne_of_gt hc]

/-- When the modulus is zero, `oneMod d 0` returns $0$. -/
@[simp]
lemma oneMod_zero (d : ℕ) : oneMod d 0 = 0 := rfl

/-- For any positive modulus $c$, the 1-indexed residue of $c$ modulo $c$ equals $c$ itself. -/
@[simp]
lemma oneMod_self {c : ℕ} (hc : 0 < c) : oneMod c c = c := by
  have hne : c ≠ 0 := Nat.ne_of_gt hc
  have hlt : c - 1 < c := Nat.sub_lt hc Nat.one_pos
  simp [oneMod, hne, Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel hc]

/-- Adding the positive modulus $c$ to a positive dividend $d$ leaves `oneMod` invariant. -/
@[simp]
lemma oneMod_add_right {d c : ℕ} (hd : 0 < d) (hc : 0 < c) :
    oneMod (d + c) c = oneMod d c := by
  have hne : c ≠ 0 := Nat.ne_of_gt hc
  have hsub : d + c - 1 = (d - 1) + c := by omega
  simp [oneMod, hne, hsub, Nat.add_mod_right]

/-- Any integer $d \in \{1, \dots, c\}$ is a fixed point of `oneMod · c`. -/
@[simp]
lemma oneMod_of_mem_Icc {d c : ℕ} (hd : 1 ≤ d) (hdc : d ≤ c) :
    oneMod d c = d := by
  have hc : 0 < c := lt_of_lt_of_le Nat.zero_lt_one (le_trans hd hdc)
  have hne : c ≠ 0 := Nat.ne_of_gt hc
  have hlt : d - 1 < c := by omega
  simp [oneMod, hne, Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel hd]

/-- For a positive modulus $c$, `oneMod d c` is always at least $1$. -/
lemma oneMod_pos {d c : ℕ} (hc : 0 < c) : 1 ≤ oneMod d c := by
  rw [oneMod_eq_of_pos hc]
  exact Nat.le_add_left 1 ((d - 1) % c)

/-- For a positive modulus $c$, `oneMod d c` is at most $c$. -/
lemma oneMod_le {d c : ℕ} (hc : 0 < c) : oneMod d c ≤ c := by
  rw [oneMod_eq_of_pos hc]
  exact Nat.succ_le_of_lt (Nat.mod_lt (d - 1) hc)

/-- For a positive modulus $c$, `oneMod d c` lies in the closed interval `Finset.Icc 1 c`. -/
lemma oneMod_mem_Icc {d c : ℕ} (hc : 0 < c) : oneMod d c ∈ Finset.Icc 1 c :=
  Finset.mem_Icc.mpr ⟨oneMod_pos hc, oneMod_le hc⟩

/-- Converting `oneMod d c` back to 0-indexed coordinates recovers `(d - 1) % c`. -/
@[simp]
lemma oneMod_sub_one_eq {d c : ℕ} (hc : 0 < c) : oneMod d c - 1 = (d - 1) % c := by
  rw [oneMod_eq_of_pos hc, Nat.add_sub_cancel]

/-- Converting `oneMod d c` to a 0-indexed offset produces a natural number strictly less than $c$.
-/
lemma oneMod_sub_one_lt {d c : ℕ} (hc : 0 < c) : oneMod d c - 1 < c := by
  rw [oneMod_sub_one_eq hc]
  exact Nat.mod_lt (d - 1) hc

/-- Circular shift by $j$ positions on `Fin δ` for $\delta > 0$, expressed as a permutation
`Equiv.Perm (Fin δ)`. -/
def circularShiftFin {δ : ℕ} (hδ : 0 < δ) (j : ℕ) : Equiv.Perm (Fin δ) where
  toFun i := ⟨(i.val + j) % δ, Nat.mod_lt _ hδ⟩
  invFun i := ⟨(i.val + (δ - j % δ)) % δ, Nat.mod_lt _ hδ⟩
  left_inv i := by
    ext
    dsimp
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
    have hmul : j + (δ - j % δ) = δ * (j / δ + 1) := by
      have hlt : j % δ < δ := Nat.mod_lt j hδ
      have hdiv := Nat.div_add_mod j δ
      have hstep : δ * (j / δ + 1) = δ * (j / δ) + δ := Nat.mul_add_one δ (j / δ)
      omega
    rw [hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  right_inv i := by
    ext
    dsimp
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
    have hmul : δ - j % δ + j = δ * (j / δ + 1) := by
      have hlt : j % δ < δ := Nat.mod_lt j hδ
      have hdiv := Nat.div_add_mod j δ
      have hstep : δ * (j / δ + 1) = δ * (j / δ) + δ := Nat.mul_add_one δ (j / δ)
      omega
    rw [hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]

/-- Value of the circularly shifted index `circularShiftFin hδ j i`. -/
@[simp]
lemma circularShiftFin_apply_val {δ : ℕ} (hδ : 0 < δ) (j : ℕ) (i : Fin δ) :
    (circularShiftFin hδ j i).val = (i.val + j) % δ := rfl

/-- The circular shift map `i ↦ (i.val + j) % δ` on `Fin δ` is injective. -/
lemma circularShift_val_injective {δ : ℕ} (hδ : 0 < δ) (j : ℕ) :
    Function.Injective (fun i : Fin δ ↦ (i.val + j) % δ) := by
  intro a b hab
  exact (circularShiftFin hδ j).injective (Fin.ext hab)

/-- The image of any subset `s : Finset (Fin δ)` under the circular shift `i ↦ (i.val + j) % δ`
has cardinality equal to `s.card`. -/
lemma card_image_circularShift {δ : ℕ} (hδ : 0 < δ) (j : ℕ) (s : Finset (Fin δ)) :
    (s.image (fun i : Fin δ ↦ (i.val + j) % δ)).card = s.card :=
  Finset.card_image_of_injective s (circularShift_val_injective hδ j)

/-- For any window size $\beta \le \delta$ and shift $j$, the circularly shifted 0-indexed window
`{ (i + j) % δ | i ∈ range β }` has exact cardinality $\beta$. -/
lemma card_image_circularShift_range {δ β : ℕ} (hβ : β ≤ δ) (j : ℕ) :
    ((Finset.range β).image (fun i ↦ (i + j) % δ)).card = β := by
  rcases Nat.eq_zero_or_pos β with rfl | hβpos
  · simp
  · have hδ : 0 < δ := lt_of_lt_of_le hβpos hβ
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_range] at ha hb
    have hfin : (⟨a, lt_of_lt_of_le ha hβ⟩ : Fin δ) = ⟨b, lt_of_lt_of_le hb hβ⟩ :=
      circularShift_val_injective hδ j hab
    exact Fin.mk.inj_iff.mp hfin

/-- For any window size $\beta \le \delta$ and shift $j$, the 1-indexed circularly shifted window
`{ oneMod (i + j) δ | i ∈ Icc 1 β }` has exact cardinality $\beta$. -/
lemma card_image_oneMod_shift_Icc {δ β : ℕ} (hβ : β ≤ δ) (j : ℕ) :
    ((Finset.Icc 1 β).image (fun i ↦ oneMod (i + j) δ)).card = β := by
  rcases Nat.eq_zero_or_pos β with rfl | hβpos
  · simp
  · have hδ : 0 < δ := lt_of_lt_of_le hβpos hβ
    rw [Finset.card_image_of_injOn, Nat.card_Icc, Nat.add_sub_cancel]
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
    have ha_lt : a - 1 < δ := by omega
    have hb_lt : b - 1 < δ := by omega
    have hmod : ((a - 1) + j) % δ = ((b - 1) + j) % δ := by
      have h1 := congrArg (· - 1) hab
      rw [oneMod_sub_one_eq hδ, oneMod_sub_one_eq hδ] at h1
      have ha_sub : a + j - 1 = (a - 1) + j := by omega
      have hb_sub : b + j - 1 = (b - 1) + j := by omega
      rwa [ha_sub, hb_sub] at h1
    have hfin : (⟨a - 1, ha_lt⟩ : Fin δ) = ⟨b - 1, hb_lt⟩ :=
      circularShift_val_injective hδ j hmod
    have heq : a - 1 = b - 1 := Fin.mk.inj_iff.mp hfin
    omega

/-! ### Shared-Cache Placement Phase -/

/-- The family of all $\bar{t}$-element profile subsets $\mathcal{P} \subseteq [P]$ indexing the
$\binom{P}{\bar{t}}$ equal-sized mini-files $W_{\mathcal{P}}^n$ of each library file $W^n$. -/
def miniFileIndices (P tBar : ℕ) : Finset (Finset (Fin P)) :=
  Finset.powersetCard tBar Finset.univ

/-- Definitional unfolding of `miniFileIndices`. -/
lemma miniFileIndices_def (P tBar : ℕ) :
    miniFileIndices P tBar = Finset.powersetCard tBar Finset.univ := rfl

/-- The family of mini-file profile subsets $\mathcal{P} \subseteq [P]$ of size $\bar{t}$ cached by
users assigned to profile $p$, i.e., $\{\mathcal{P} \subseteq [P] : |\mathcal{P}| = \bar{t} \land
p \in \mathcal{P}\}$. -/
def profileCacheIndices (P tBar : ℕ) (p : Fin P) : Finset (Finset (Fin P)) :=
  (miniFileIndices P tBar).filter (fun S ↦ p ∈ S)

/-- Definitional unfolding of `profileCacheIndices`. -/
lemma profileCacheIndices_def (P tBar : ℕ) (p : Fin P) :
    profileCacheIndices P tBar p = (miniFileIndices P tBar).filter (fun S ↦ p ∈ S) := rfl

/-- The family of mini-file profile subsets $\mathcal{P} \subseteq [P]$ of size $\bar{t}$ not stored
in the cache of profile $p$, i.e., $\{\mathcal{P} \subseteq [P] : |\mathcal{P}| = \bar{t} \land
p \notin \mathcal{P}\}$. -/
def uncachedMiniFileIndices (P tBar : ℕ) (p : Fin P) : Finset (Finset (Fin P)) :=
  (miniFileIndices P tBar).filter (fun S ↦ p ∉ S)

/-- Definitional unfolding of `uncachedMiniFileIndices`. -/
lemma uncachedMiniFileIndices_def (P tBar : ℕ) (p : Fin P) :
    uncachedMiniFileIndices P tBar p = (miniFileIndices P tBar).filter (fun S ↦ p ∉ S) := rfl

/-- The complete library cache content $\mathcal{Z}_p$ associated with profile $p$, indexed by pairs
$(n, \mathcal{P}) \in [N] \times \mathcal{Z}_p^{(1)}$ with $|\mathcal{P}| = \bar{t}$ and
$p \in \mathcal{P}$. -/
def libraryProfileCache (N P tBar : ℕ) (p : Fin P) : Finset (Fin N × Finset (Fin P)) :=
  Finset.univ ×ˢ profileCacheIndices P tBar p

/-- Definitional unfolding of `libraryProfileCache`. -/
lemma libraryProfileCache_def (N P tBar : ℕ) (p : Fin P) :
    libraryProfileCache N P tBar p = Finset.univ ×ˢ profileCacheIndices P tBar p := rfl

/-- A profile subset $S$ belongs to `miniFileIndices P tBar` if and only if $|S| = \bar{t}$. -/
@[simp]
lemma mem_miniFileIndices {P tBar : ℕ} {S : Finset (Fin P)} :
    S ∈ miniFileIndices P tBar ↔ S.card = tBar := by
  simp [miniFileIndices]

/-- Each file is split into $\binom{P}{\bar{t}}$ mini-files. -/
@[simp]
lemma card_miniFileIndices (P tBar : ℕ) :
    (miniFileIndices P tBar).card = P.choose tBar := by
  simp [miniFileIndices]

/-- A profile subset $S$ belongs to `profileCacheIndices P tBar p` if and only if $|S| = \bar{t}$
and $p \in S$. -/
@[simp]
lemma mem_profileCacheIndices {P tBar : ℕ} {p : Fin P} {S : Finset (Fin P)} :
    S ∈ profileCacheIndices P tBar p ↔ S.card = tBar ∧ p ∈ S := by
  simp [profileCacheIndices]

/-- A profile subset $S$ belongs to `uncachedMiniFileIndices P tBar p` if and only if
$|S| = \bar{t}$ and $p \notin S$. -/
@[simp]
lemma mem_uncachedMiniFileIndices {P tBar : ℕ} {p : Fin P} {S : Finset (Fin P)} :
    S ∈ uncachedMiniFileIndices P tBar p ↔ S.card = tBar ∧ p ∉ S := by
  simp [uncachedMiniFileIndices]

/-- Membership characterization for `libraryProfileCache`. -/
@[simp]
lemma mem_libraryProfileCache {N P tBar : ℕ} {p : Fin P} {x : Fin N × Finset (Fin P)} :
    x ∈ libraryProfileCache N P tBar p ↔ x.2.card = tBar ∧ p ∈ x.2 := by
  simp [libraryProfileCache]

/-- The cached and uncached mini-file index families for profile $p$ union to the full family of
mini-file indices. -/
lemma profileCacheIndices_union_uncached (P tBar : ℕ) (p : Fin P) :
    profileCacheIndices P tBar p ∪ uncachedMiniFileIndices P tBar p = miniFileIndices P tBar :=
  Finset.filter_union_filter_not_eq _ (miniFileIndices P tBar)

/-- The cached and uncached mini-file index families for profile $p$ are disjoint. -/
lemma profileCacheIndices_disjoint_uncached (P tBar : ℕ) (p : Fin P) :
    Disjoint (profileCacheIndices P tBar p) (uncachedMiniFileIndices P tBar p) :=
  Finset.disjoint_filter_filter_not (miniFileIndices P tBar) (miniFileIndices P tBar)
    (fun S ↦ p ∈ S)

/-- For $\bar{t} \ge 1$, each profile $p$ caches exactly $\binom{P - 1}{\bar{t} - 1}$ mini-files of
each library file. -/
theorem card_profileCacheIndices (P tBar : ℕ) (ht : 1 ≤ tBar) (p : Fin P) :
    (profileCacheIndices P tBar p).card = (P - 1).choose (tBar - 1) := by
  have hbij : (profileCacheIndices P tBar p).card =
      (Finset.powersetCard (tBar - 1) (Finset.univ.erase p)).card := by
    refine Finset.card_bij (fun S _ ↦ S.erase p) ?_ ?_ ?_
    · intro S hS
      rw [mem_profileCacheIndices] at hS
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.erase_subset_erase p (Finset.subset_univ S), ?_⟩
      rw [Finset.card_erase_of_mem hS.2, hS.1]
    · intro S₁ hS₁ S₂ hS₂ hEq
      rw [mem_profileCacheIndices] at hS₁ hS₂
      rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, hEq]
    · intro T hT
      rw [Finset.mem_powersetCard, Finset.subset_erase] at hT
      refine ⟨insert p T, ?_, Finset.erase_insert hT.1.2⟩
      rw [mem_profileCacheIndices]
      refine ⟨?_, Finset.mem_insert_self p T⟩
      rw [Finset.card_insert_of_notMem hT.1.2, hT.2, Nat.sub_add_cancel ht]
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ p),
    Finset.card_univ, Fintype.card_fin]

/-- The number of mini-files of a given file not cached by profile $p$ equals
$\binom{P - 1}{\bar{t}}$. -/
theorem card_uncachedMiniFileIndices (P tBar : ℕ) (p : Fin P) :
    (uncachedMiniFileIndices P tBar p).card = (P - 1).choose tBar := by
  have heq : uncachedMiniFileIndices P tBar p =
      Finset.powersetCard tBar (Finset.univ.erase p) := by
    ext S
    simp [Finset.mem_powersetCard, Finset.subset_erase, and_comm]
  rw [heq, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ p),
    Finset.card_univ, Fintype.card_fin]

/-- Across all $N$ files in the library, profile $p$ caches $N \binom{P - 1}{\bar{t} - 1}$
mini-files in total. -/
theorem card_libraryProfileCache (N P tBar : ℕ) (ht : 1 ≤ tBar) (p : Fin P) :
    (libraryProfileCache N P tBar p).card = N * (P - 1).choose (tBar - 1) := by
  rw [libraryProfileCache, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    card_profileCacheIndices P tBar ht p]

/-- The fraction of each file stored in the cache of profile $p$ equals the cache ratio
$\gamma = \bar{t} / P$. -/
theorem profile_cache_ratio_eq (P tBar : ℕ) (hP : 0 < P) (ht : 1 ≤ tBar) (htP : tBar ≤ P)
    (p : Fin P) :
    ((profileCacheIndices P tBar p).card : ℚ) / (miniFileIndices P tBar).card =
      (tBar : ℚ) / P := by
  rw [card_profileCacheIndices P tBar ht p, card_miniFileIndices]
  have hcomb : P * (P - 1).choose (tBar - 1) = P.choose tBar * tBar := by
    have h1 := Nat.add_one_mul_choose_eq (P - 1) (tBar - 1)
    rwa [Nat.sub_add_cancel hP, Nat.sub_add_cancel ht] at h1
  have hcombQ :
      (P : ℚ) * ((P - 1).choose (tBar - 1) : ℚ) = (P.choose tBar : ℚ) * (tBar : ℚ) := by
    exact_mod_cast hcomb
  have hP_ne : (P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hP)
  have hchoose_ne : (P.choose tBar : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos htP))
  rw [div_eq_div_iff hchoose_ne hP_ne]
  linarith

/-- The number of uncached mini-files per file for profile $p$ satisfies
$\binom{P - 1}{\bar{t}} = (1 - \gamma) \binom{P}{\bar{t}}$ where $\gamma = \bar{t} / P$. -/
theorem uncached_card_eq_one_sub_gamma (P tBar : ℕ) (hP : 0 < P) (htP : tBar ≤ P)
    (γ : ℚ) (hγ : γ = (tBar : ℚ) / P) (p : Fin P) :
    ((uncachedMiniFileIndices P tBar p).card : ℚ) = (1 - γ) * (P.choose tBar : ℚ) := by
  subst hγ
  rcases Nat.eq_zero_or_pos tBar with rfl | ht
  · simp [card_uncachedMiniFileIndices]
  · have hunion : (profileCacheIndices P tBar p).card + (uncachedMiniFileIndices P tBar p).card =
        P.choose tBar := by
      rw [← Finset.card_union_of_disjoint (profileCacheIndices_disjoint_uncached P tBar p),
        profileCacheIndices_union_uncached, card_miniFileIndices]
    have hratio := profile_cache_ratio_eq P tBar hP ht htP p
    rw [card_miniFileIndices] at hratio
    have hchoose_ne : (P.choose tBar : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos htP))
    have hcached : ((profileCacheIndices P tBar p).card : ℚ) =
        ((tBar : ℚ) / P) * (P.choose tBar : ℚ) :=
      (div_eq_iff hchoose_ne).mp hratio
    have hsumQ : ((profileCacheIndices P tBar p).card : ℚ) +
        ((uncachedMiniFileIndices P tBar p).card : ℚ) = (P.choose tBar : ℚ) := by
      exact_mod_cast hunion
    linarith

/-! ### Physical-Layer MISO Downlink Signal Model -/

/-- Baseband signal received by a single-antenna user with channel vector
$\mathbf{h} \in \mathbb{C}^L$ and additive noise $n \in \mathbb{C}$ when the $L$-antenna base
station transmits $\mathbf{x} \in \mathbb{C}^L$: $y = \mathbf{h}^{\mathrm{H}} \mathbf{x} + n$. -/
noncomputable def misoReceivedSignal {L : ℕ} (h x : EuclideanSpace ℂ (Fin L)) (n : ℂ) : ℂ :=
  inner ℂ h x + n

/-- Definitional unfolding of `misoReceivedSignal`. -/
lemma misoReceivedSignal_def {L : ℕ} (h x : EuclideanSpace ℂ (Fin L)) (n : ℂ) :
    misoReceivedSignal h x n = inner ℂ h x + n := rfl

/-- Explicit coordinate expansion of the received MISO downlink signal as
$\sum_{i=1}^L h_i^* x_i + n$. -/
lemma misoReceivedSignal_eq_sum {L : ℕ} (h x : EuclideanSpace ℂ (Fin L)) (n : ℂ) :
    misoReceivedSignal h x n = (∑ i : Fin L, star (h i) * x i) + n := by
  simp only [misoReceivedSignal, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Pi.star_apply, mul_comm]

/-- Superposition expansion of the received MISO signal when the transmit vector is a linear
combination $\mathbf{x} = \sum_{i \in s} W_i \mathbf{w}_i$ of precoded data symbols. -/
lemma misoReceivedSignal_superposition {L : ℕ} {ι : Type*} (s : Finset ι)
    (h : EuclideanSpace ℂ (Fin L)) (w : ι → EuclideanSpace ℂ (Fin L)) (W : ι → ℂ) (n : ℂ) :
    misoReceivedSignal h (∑ i ∈ s, W i • w i) n =
      (∑ i ∈ s, W i * inner ℂ h (w i)) + n := by
  simp only [misoReceivedSignal, inner_sum, inner_smul_right]

/-- Joint cache-aided interference removal and zero-forcing cancellation: subtracting the locally
cached signal contribution
$\sum_{i \in \mathrm{cached}} W_i \langle \mathbf{h}, \mathbf{w}_i \rangle$ under zero-forcing
nulling $\langle \mathbf{h}, \mathbf{w}_i \rangle = 0$ on all remaining non-desired streams
isolates the desired streams plus noise. -/
theorem misoReceivedSignal_cache_and_zf_cancel {L : ℕ} {ι : Type*} [DecidableEq ι]
    (s cached desired : Finset ι) (hsub : cached ⊆ s) (hdes : desired ⊆ s \ cached)
    (h : EuclideanSpace ℂ (Fin L)) (w : ι → EuclideanSpace ℂ (Fin L)) (W : ι → ℂ) (n : ℂ)
    (hzf : ∀ i ∈ (s \ cached) \ desired, inner ℂ h (w i) = 0) :
    misoReceivedSignal h (∑ i ∈ s, W i • w i) n -
        (∑ i ∈ cached, W i * inner ℂ h (w i)) =
      (∑ i ∈ desired, W i * inner ℂ h (w i)) + n := by
  rw [misoReceivedSignal_superposition, ← Finset.sum_sdiff hsub]
  have hcancel :
      ((∑ i ∈ s \ cached, W i * inner ℂ h (w i)) +
          ∑ i ∈ cached, W i * inner ℂ h (w i)) + n -
        (∑ i ∈ cached, W i * inner ℂ h (w i)) =
      (∑ i ∈ s \ cached, W i * inner ℂ h (w i)) + n := by ring
  rw [hcancel, ← Finset.sum_sdiff hdes]
  have hzero : ∑ i ∈ (s \ cached) \ desired, W i * inner ℂ h (w i) = 0 := by
    refine Finset.sum_eq_zero (fun i hi ↦ ?_)
    rw [hzf i hi, mul_zero]
  rw [hzero, zero_add]

/-! ### Resource Allocation, Profile Lengths, CC/UC Partitioning & Design Parameters -/

/-- The subset of active users $\mathcal{U}_p = \{k : \mathsf{p}[k] = p\}$ assigned to caching
profile $p$. -/
def profileUsers {User : Type*} [Fintype User] {P : ℕ}
    (pAssign : User → Fin P) (p : Fin P) : Finset User :=
  Finset.univ.filter (fun k ↦ pAssign k = p)

/-- Definitional unfolding of `profileUsers`. -/
lemma profileUsers_def {User : Type*} [Fintype User] {P : ℕ}
    (pAssign : User → Fin P) (p : Fin P) :
    profileUsers pAssign p = Finset.univ.filter (fun k ↦ pAssign k = p) := rfl

/-- Membership characterization for `profileUsers`. -/
@[simp]
lemma mem_profileUsers {User : Type*} [Fintype User] {P : ℕ}
    {pAssign : User → Fin P} {p : Fin P} {k : User} :
    k ∈ profileUsers pAssign p ↔ pAssign k = p := by
  simp [profileUsers]

/-- The profile user sets $\mathcal{U}_1, \dots, \mathcal{U}_P$ partition the active user
population, so the sum of their cardinalities equals the total number of active users. -/
theorem sum_card_profileUsers {User : Type*} [Fintype User] {P : ℕ}
    (pAssign : User → Fin P) :
    (∑ p : Fin P, (profileUsers pAssign p).card) = Fintype.card User := by
  simp only [profileUsers]
  exact Finset.card_eq_sum_card_fiberwise (f := pAssign)
    (fun k _ ↦ Finset.mem_univ (pAssign k)) |>.symm.trans Finset.card_univ

/-- Total number of active users $K = \sum_{p=1}^P \eta_p$ across the $P$ caching profiles. -/
def totalActiveUsers (P : ℕ) (η : ℕ → ℕ) : ℕ :=
  ∑ p ∈ Finset.Icc 1 P, η p

/-- Definitional unfolding of `totalActiveUsers`. -/
lemma totalActiveUsers_def (P : ℕ) (η : ℕ → ℕ) :
    totalActiveUsers P η = ∑ p ∈ Finset.Icc 1 P, η p := rfl

/-- Number of users $\delta_p = \min(\hat{\eta}, \eta_p)$ assigned to profile $p$ and served during
the coded caching (CC) delivery step. -/
def ccProfileLength (ηHat : ℕ) (η : ℕ → ℕ) (p : ℕ) : ℕ :=
  min ηHat (η p)

/-- Definitional unfolding of `ccProfileLength`. -/
lemma ccProfileLength_def (ηHat : ℕ) (η : ℕ → ℕ) (p : ℕ) :
    ccProfileLength ηHat η p = min ηHat (η p) := rfl

/-- Number of excess users $\eta_p - \min(\hat{\eta}, \eta_p) = \max(0, \eta_p - \hat{\eta})$
assigned to profile $p$ and excluded from the CC step to be served during the unicast (UC) delivery
step. -/
def ucProfileLength (ηHat : ℕ) (η : ℕ → ℕ) (p : ℕ) : ℕ :=
  η p - min ηHat (η p)

/-- Definitional unfolding of `ucProfileLength`. -/
lemma ucProfileLength_def (ηHat : ℕ) (η : ℕ → ℕ) (p : ℕ) :
    ucProfileLength ηHat η p = η p - min ηHat (η p) := rfl

/-- In natural-number truncated subtraction, `ucProfileLength ηHat η p` coincides with
$\eta_p - \hat{\eta}$. -/
lemma ucProfileLength_eq_sub (ηHat : ℕ) (η : ℕ → ℕ) (p : ℕ) :
    ucProfileLength ηHat η p = η p - ηHat := by
  simp only [ucProfileLength]
  omega

/-- Total number of users $K_M = \sum_{p=1}^P \delta_p = \sum_{p=1}^P \min(\hat{\eta}, \eta_p)$
served during the CC delivery step. -/
def ccUsersCount (P ηHat : ℕ) (η : ℕ → ℕ) : ℕ :=
  ∑ p ∈ Finset.Icc 1 P, ccProfileLength ηHat η p

/-- Definitional unfolding of `ccUsersCount`. -/
lemma ccUsersCount_def (P ηHat : ℕ) (η : ℕ → ℕ) :
    ccUsersCount P ηHat η = ∑ p ∈ Finset.Icc 1 P, ccProfileLength ηHat η p := rfl

/-- Total number of users $K_U = \sum_{p=1}^P \max(0, \eta_p - \hat{\eta})$ served during the UC
delivery step. -/
def ucUsersCount (P ηHat : ℕ) (η : ℕ → ℕ) : ℕ :=
  ∑ p ∈ Finset.Icc 1 P, ucProfileLength ηHat η p

/-- Definitional unfolding of `ucUsersCount`. -/
lemma ucUsersCount_def (P ηHat : ℕ) (η : ℕ → ℕ) :
    ucUsersCount P ηHat η = ∑ p ∈ Finset.Icc 1 P, ucProfileLength ηHat η p := rfl

/-- Number of non-empty sliding windows $\phi_p = \max(\beta, \delta_p)$ associated with profile $p$
in the elevation process when $\delta_p > 0$. -/
def windowCountA (β ηHat : ℕ) (η : ℕ → ℕ) (p : ℕ) : ℕ :=
  max β (ccProfileLength ηHat η p)

/-- Definitional unfolding of `windowCountA`. -/
lemma windowCountA_def (β ηHat : ℕ) (η : ℕ → ℕ) (p : ℕ) :
    windowCountA β ηHat η p = max β (ccProfileLength ηHat η p) := rfl

/-- Active transmission window count $D(\delta_p)$, equal to $\phi_p = \max(\beta, \delta_p)$ when
$\delta_p \ne 0$ and $0$ when $\delta_p = 0$. -/
def activeWindowCountA (β ηHat : ℕ) (η : ℕ → ℕ) (p : ℕ) : ℕ :=
  if ccProfileLength ηHat η p = 0 then 0 else windowCountA β ηHat η p

/-- Definitional unfolding of `activeWindowCountA`. -/
lemma activeWindowCountA_def (β ηHat : ℕ) (η : ℕ → ℕ) (p : ℕ) :
    activeWindowCountA β ηHat η p =
      if ccProfileLength ηHat η p = 0 then 0 else windowCountA β ηHat η p := rfl

/-- Number of subpackets $S_{\mathrm{A}} = \beta' = \beta \binom{P - \bar{t} - 1}{Q - \bar{t} - 1}$
into which each mini-file $W_{\mathcal{P}}^n$ is split under the first transmission strategy. -/
def subpacketsPerMiniFileA (P tBar Q β : ℕ) : ℕ :=
  β * (P - tBar - 1).choose (Q - tBar - 1)

/-- Definitional unfolding of `subpacketsPerMiniFileA`. -/
lemma subpacketsPerMiniFileA_def (P tBar Q β : ℕ) :
    subpacketsPerMiniFileA P tBar Q β = β * (P - tBar - 1).choose (Q - tBar - 1) := rfl

/-- Combinatorial multiplicity parameter $\nu_1 = \binom{Q - 2}{Q - \bar{t} - 2}$ counting the
number of subpackets received per transmission quintuple in the second transmission strategy. -/
def nu1 (Q tBar : ℕ) : ℕ :=
  (Q - 2).choose (Q - tBar - 2)

/-- Definitional unfolding of `nu1`. -/
lemma nu1_def (Q tBar : ℕ) : nu1 Q tBar = (Q - 2).choose (Q - tBar - 2) := rfl

/-- Combinatorial multiplicity parameter $\nu_2 = \binom{Q - 1}{Q - \bar{t} - 1}$ counting the
number of subpackets received per transmission triple in the first transmission strategy. -/
def nu2 (Q tBar : ℕ) : ℕ :=
  (Q - 1).choose (Q - tBar - 1)

/-- Definitional unfolding of `nu2`. -/
lemma nu2_def (Q tBar : ℕ) : nu2 Q tBar = (Q - 1).choose (Q - tBar - 1) := rfl

/-- Residual user count $\theta = \alpha - \hat{\eta} \lfloor \alpha / \hat{\eta} \rfloor$ selected
from the primary profile $r$ in the second transmission strategy when $\alpha / \hat{\eta}$ is not
an integer. -/
def thetaB (α ηHat : ℕ) : ℕ :=
  α - ηHat * (α / ηHat)

/-- Definitional unfolding of `thetaB`. -/
lemma thetaB_def (α ηHat : ℕ) : thetaB α ηHat = α - ηHat * (α / ηHat) := rfl

/-- Number of subpackets
$S_{\mathrm{B}} = \alpha' = (\hat{\eta} \bar{t} + \alpha) \binom{P - \bar{t} - 1}{Q - \bar{t} - 1}
\binom{Q - 2}{Q - \bar{t} - 2}$ into which each mini-file is split under the second transmission
strategy. -/
def subpacketsPerMiniFileB (P tBar Q α ηHat : ℕ) : ℕ :=
  (ηHat * tBar + α) * (P - tBar - 1).choose (Q - tBar - 1) * nu1 Q tBar

/-- Definitional unfolding of `subpacketsPerMiniFileB`. -/
lemma subpacketsPerMiniFileB_def (P tBar Q α ηHat : ℕ) :
    subpacketsPerMiniFileB P tBar Q α ηHat =
      (ηHat * tBar + α) * (P - tBar - 1).choose (Q - tBar - 1) * nu1 Q tBar := rfl

/-- Natural-number ceiling division $\lceil a / b \rceil = (a + b - 1) / b$ for $b > 0$. -/
def ceilDiv (a b : ℕ) : ℕ :=
  (a + b - 1) / b

/-- Definitional unfolding of `ceilDiv`. -/
lemma ceilDiv_def (a b : ℕ) : ceilDiv a b = (a + b - 1) / b := rfl

/-- When the delivery parameter satisfies $\hat{\eta} \le \eta_1$, the first profile has CC length
$\delta_1 = \hat{\eta}$. -/
@[simp]
lemma ccProfileLength_one_eq {ηHat : ℕ} {η : ℕ → ℕ} (h : ηHat ≤ η 1) :
    ccProfileLength ηHat η 1 = ηHat :=
  min_eq_left h

/-- If the profile lengths $\eta_p$ are sorted in non-increasing order ($\eta_p \ge \eta_q$ for
$p \le q$), then the CC profile lengths $\delta_p = \min(\hat{\eta}, \eta_p)$ are also
non-increasing. -/
lemma ccProfileLength_antitone {P ηHat : ℕ} {η : ℕ → ℕ}
    (hη : ∀ ⦃p q : ℕ⦄, p ∈ Finset.Icc 1 P → q ∈ Finset.Icc 1 P → p ≤ q → η q ≤ η p)
    {p q : ℕ} (hp : p ∈ Finset.Icc 1 P) (hq : q ∈ Finset.Icc 1 P) (hpq : p ≤ q) :
    ccProfileLength ηHat η q ≤ ccProfileLength ηHat η p := by
  simp only [ccProfileLength]
  exact min_le_min_left ηHat (hη hp hq hpq)

/-- If the profile lengths $\eta_p$ are sorted in non-increasing order, then the sliding-window
counts $\phi_p = \max(\beta, \delta_p)$ are also non-increasing ($\phi_1 \ge \dots \ge \phi_P$). -/
lemma windowCountA_antitone {P β ηHat : ℕ} {η : ℕ → ℕ}
    (hη : ∀ ⦃p q : ℕ⦄, p ∈ Finset.Icc 1 P → q ∈ Finset.Icc 1 P → p ≤ q → η q ≤ η p)
    {p q : ℕ} (hp : p ∈ Finset.Icc 1 P) (hq : q ∈ Finset.Icc 1 P) (hpq : p ≤ q) :
    windowCountA β ηHat η q ≤ windowCountA β ηHat η p := by
  simp only [windowCountA]
  exact max_le_max_left β (ccProfileLength_antitone hη hp hq hpq)

/-- When $\delta_p > 0$, the active window count $D(\delta_p)$ coincides with $\phi_p$. -/
lemma activeWindowCountA_eq_windowCountA_of_pos {β ηHat : ℕ} {η : ℕ → ℕ} {p : ℕ}
    (hpos : 0 < ccProfileLength ηHat η p) :
    activeWindowCountA β ηHat η p = windowCountA β ηHat η p := by
  simp [activeWindowCountA, Nat.ne_of_gt hpos]

/-- For every profile $p$, the CC user count $\delta_p$ and UC user count $\eta_p - \delta_p$ sum to
the profile length $\eta_p$. -/
@[simp]
lemma ccProfileLength_add_ucProfileLength (ηHat : ℕ) (η : ℕ → ℕ) (p : ℕ) :
    ccProfileLength ηHat η p + ucProfileLength ηHat η p = η p := by
  simp only [ccProfileLength, ucProfileLength]
  exact Nat.add_sub_of_le (min_le_right ηHat (η p))

/-- The total CC users $K_M$ and total UC users $K_U$ sum to the total active users $K$. -/
@[simp]
lemma ccUsersCount_add_ucUsersCount (P ηHat : ℕ) (η : ℕ → ℕ) :
    ccUsersCount P ηHat η + ucUsersCount P ηHat η = totalActiveUsers P η := by
  simp only [ccUsersCount, ucUsersCount, totalActiveUsers, ← Finset.sum_add_distrib,
    ccProfileLength_add_ucProfileLength]

/-- No users are relegated to unicast delivery ($K_U = 0$) if and only if every profile $p \in [P]$
has length $\eta_p \le \hat{\eta}$. -/
lemma ucUsersCount_eq_zero_iff (P ηHat : ℕ) (η : ℕ → ℕ) :
    ucUsersCount P ηHat η = 0 ↔ ∀ p ∈ Finset.Icc 1 P, η p ≤ ηHat := by
  simp only [ucUsersCount, Finset.sum_eq_zero_iff, ucProfileLength_eq_sub, Nat.sub_eq_zero_iff_le]

/-- When $K_U = 0$, all $K$ active users are served during the CC delivery step ($K_M = K$). -/
lemma ccUsersCount_eq_totalActiveUsers_of_ucUsersCount_eq_zero {P ηHat : ℕ} {η : ℕ → ℕ}
    (h0 : ucUsersCount P ηHat η = 0) :
    ccUsersCount P ηHat η = totalActiveUsers P η := by
  have hsum := ccUsersCount_add_ucUsersCount P ηHat η
  omega

/-- If $P \ge 1$ and the delivery parameter satisfies $\hat{\eta} < \eta_1$, then at least one user
must be served during the UC delivery step ($K_U > 0$). -/
lemma ucUsersCount_pos_of_lt_first {P ηHat : ℕ} {η : ℕ → ℕ} (hP : 1 ≤ P) (h : ηHat < η 1) :
    0 < ucUsersCount P ηHat η := by
  have h1 : 1 ∈ Finset.Icc 1 P := Finset.mem_Icc.mpr ⟨le_rfl, hP⟩
  have hpos : 0 < ucProfileLength ηHat η 1 := by
    rw [ucProfileLength_eq_sub]
    omega
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h1)

/-- The residual user count $\theta = \alpha - \hat{\eta} \lfloor \alpha / \hat{\eta} \rfloor$
equals the remainder $\alpha \bmod \hat{\eta}$. -/
lemma thetaB_eq_mod (α ηHat : ℕ) : thetaB α ηHat = α % ηHat := by
  simp only [thetaB]
  have hdiv := Nat.div_add_mod α ηHat
  omega

/-- Decomposition $\alpha = \hat{\eta} \lfloor \alpha / \hat{\eta} \rfloor + \theta$. -/
@[simp]
lemma etaHat_mul_div_add_thetaB (α ηHat : ℕ) :
    ηHat * (α / ηHat) + thetaB α ηHat = α := by
  rw [thetaB_eq_mod, Nat.div_add_mod]

/-- When $\alpha$ is not divisible by $\hat{\eta}$, the residual user count $\theta$ is strictly
positive. -/
lemma thetaB_pos_of_not_dvd {α ηHat : ℕ} (hndvd : ¬ ηHat ∣ α) : 0 < thetaB α ηHat := by
  rw [thetaB_eq_mod]
  have hne : α % ηHat ≠ 0 := fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
  exact Nat.pos_of_ne_zero hne

/-- For $\hat{\eta} > 0$, the residual user count $\theta$ is strictly less than $\hat{\eta}$. -/
lemma thetaB_lt {α ηHat : ℕ} (hη : 0 < ηHat) : thetaB α ηHat < ηHat := by
  rw [thetaB_eq_mod]
  exact Nat.mod_lt α hη

/-- When $\hat{\eta} > 0$ does not divide $\alpha$, the ceiling quotient $\lceil \alpha / \hat{\eta}
\rceil$ equals $\lfloor \alpha / \hat{\eta} \rfloor + 1$. -/
lemma ceilDiv_eq_div_add_one_of_not_dvd {α ηHat : ℕ} (hη : 0 < ηHat) (hndvd : ¬ ηHat ∣ α) :
    ceilDiv α ηHat = α / ηHat + 1 := by
  simp only [ceilDiv]
  have hmod_pos : 0 < α % ηHat := by
    have hne : α % ηHat ≠ 0 := fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
    exact Nat.pos_of_ne_zero hne
  have hmod_lt : α % ηHat < ηHat := Nat.mod_lt α hη
  have hrew : α + ηHat - 1 = (α % ηHat - 1) + (α / ηHat + 1) * ηHat := by
    have hdiv : (α / ηHat) * ηHat + α % ηHat = α := by rw [mul_comm, Nat.div_add_mod]
    have hstep : (α / ηHat + 1) * ηHat = (α / ηHat) * ηHat + ηHat := Nat.add_one_mul (α / ηHat) ηHat
    omega
  rw [hrew, Nat.add_mul_div_right _ _ hη]
  have hlt : α % ηHat - 1 < ηHat := lt_of_le_of_lt (Nat.sub_le _ _) hmod_lt
  rw [Nat.div_eq_zero_iff.mpr (Or.inr hlt), zero_add]

/-- When $\hat{\eta} > 0$ divides $\alpha$, the ceiling quotient $\lceil \alpha / \hat{\eta} \rceil$
equals the exact quotient $\alpha / \hat{\eta}$. -/
lemma ceilDiv_eq_div_of_dvd {α ηHat : ℕ} (hη : 0 < ηHat) (hdvd : ηHat ∣ α) :
    ceilDiv α ηHat = α / ηHat := by
  simp only [ceilDiv]
  have hmod : α % ηHat = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hrew : α + ηHat - 1 = (ηHat - 1) + (α / ηHat) * ηHat := by
    have hdiv : (α / ηHat) * ηHat + α % ηHat = α := by rw [mul_comm, Nat.div_add_mod]
    omega
  rw [hrew, Nat.add_mul_div_right _ _ hη]
  have hlt : ηHat - 1 < ηHat := Nat.sub_lt hη Nat.one_pos
  rw [Nat.div_eq_zero_iff.mpr (Or.inr hlt), zero_add]

/-! ### Parameter Feasibility Conditions and Derivations -/

/-- Joint feasibility constraints on the design parameters $(Q, \beta)$ required to serve $Q$
profiles each with at most $\beta$ users:
$\bar{t} + 1 \le Q \le \bar{t} + \lceil \alpha / \beta \rceil$ and
$\beta \le \min(\alpha, \hat{\eta})$. -/
def Remark1Conditions (tBar Q α β ηHat : ℕ) : Prop :=
  tBar + 1 ≤ Q ∧ Q ≤ tBar + ceilDiv α β ∧ β ≤ min α ηHat

/-- Definitional unfolding of `Remark1Conditions`. -/
lemma Remark1Conditions_def (tBar Q α β ηHat : ℕ) :
    Remark1Conditions tBar Q α β ηHat ↔
      tBar + 1 ≤ Q ∧ Q ≤ tBar + ceilDiv α β ∧ β ≤ min α ηHat := Iff.rfl

/-- Upper bound $Q \le \bar{t} + \lceil \alpha / \beta \rceil$ derived from the inter-stream
interference suppression condition $Q \beta - 1 - \bar{t} \beta \le \alpha - 1$: each of the at most
$Q \beta$ concurrently served users experiences at most $Q \beta - 1$ interfering streams, cancels
up to $\bar{t} \beta$ streams using local cache content, and relies on $\alpha - 1$ spatial degrees
of freedom to null the remaining interference. -/
theorem remark_conditions_Q_upper_of_interference {α β Q tBar : ℕ}
    (hβ : 0 < β) (ht : tBar ≤ Q) (h_interf : Q * β - 1 - tBar * β ≤ α - 1)
    (hα : 1 ≤ α) (hQβ : 1 ≤ (Q - tBar) * β) :
    Q ≤ tBar + ceilDiv α β := by
  have hsub : (Q - tBar) * β - 1 ≤ α - 1 := by
    rw [Nat.sub_mul]
    omega
  have hmul : (Q - tBar) * β ≤ α := by omega
  have hdiv : Q - tBar ≤ ceilDiv α β := by
    rw [ceilDiv, Nat.le_div_iff_mul_le hβ]
    omega
  omega

/-- Upper bound $\beta \le \min(\alpha, \hat{\eta})$ derived from the CC profile cap
$\beta \le \hat{\eta}$ and the intra-profile spatial multiplexing constraint
$\min(\beta, \delta_1) \le \alpha$ for profile $1$ with $\delta_1 = \hat{\eta}$. -/
theorem remark_conditions_beta_le_min {α β ηHat : ℕ} {η : ℕ → ℕ}
    (hη1 : ηHat ≤ η 1) (hβ_eta : β ≤ ηHat)
    (h_intra : min β (ccProfileLength ηHat η 1) ≤ α) :
    β ≤ min α ηHat := by
  rw [ccProfileLength_one_eq hη1, min_eq_left hβ_eta] at h_intra
  exact le_min h_intra hβ_eta

/-- In the small-multiplexing regime $\alpha \le \hat{\eta}$ with $\alpha \ge 1$, the parameter
selection $\beta = \alpha$ and $Q = \bar{t} + 1$ satisfies `Remark1Conditions`. -/
theorem remark_conditions_regime1 {tBar α ηHat : ℕ} (hα : 1 ≤ α) (hα_le : α ≤ ηHat) :
    Remark1Conditions tBar (tBar + 1) α α ηHat := by
  refine ⟨le_rfl, ?_, le_min le_rfl hα_le⟩
  rw [ceilDiv_eq_div_of_dvd hα dvd_rfl, Nat.div_self hα]

/-- In the large-multiplexing regime $\alpha > \hat{\eta} > 0$, the parameter selection
$\beta = \hat{\eta}$ and any $Q$ satisfying
$\bar{t} + 1 \le Q \le \bar{t} + \lceil \alpha / \hat{\eta} \rceil$ satisfies `Remark1Conditions`.
-/
theorem remark_conditions_regime2 {tBar Q α ηHat : ℕ}
    (hη_lt : ηHat < α) (hQ_low : tBar + 1 ≤ Q) (hQ_high : Q ≤ tBar + ceilDiv α ηHat) :
    Remark1Conditions tBar Q α ηHat ηHat :=
  ⟨hQ_low, hQ_high, le_min (le_of_lt hη_lt) le_rfl⟩

/-- Specifically, in the large-multiplexing regime $\alpha > \hat{\eta} > 0$, choosing
$Q = \bar{t} + \lceil \alpha / \hat{\eta} \rceil$ and $\beta = \hat{\eta}$ satisfies
`Remark1Conditions`. -/
theorem remark_conditions_regime2_strategyB {tBar α ηHat : ℕ}
    (hη : 0 < ηHat) (hη_lt : ηHat < α) :
    Remark1Conditions tBar (tBar + ceilDiv α ηHat) α ηHat ηHat := by
  refine remark_conditions_regime2 hη_lt ?_ le_rfl
  have hpos : 1 ≤ ceilDiv α ηHat := by
    rw [ceilDiv, Nat.le_div_iff_mul_le hη]
    omega
  omega

/-! ### Illustrative System Configurations -/

/-- Profile assignment of the $7$ stationary active users $\{1, \dots, 7\}$ in the $3$-profile
dynamic network illustration, where users $\{1, 3\}$ belong to profile $1$, users $\{4, 5, 6\}$
belong to profile $2$, and users $\{2, 7\}$ belong to profile $3$ (represented in 0-indexed `Fin 3`
as `0, 1, 2`), while users $\{8, 9, 10\}$ depart and $\{11, 12, 13, 14\}$ enter the network. -/
def fig1ProfileAssign : Fin 7 → Fin 3
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => 1
  | ⟨6, _⟩ => 2

/-- Verification of the profile user counts $(|\mathcal{U}_1|, |\mathcal{U}_2|, |\mathcal{U}_3|) =
(2, 3, 2)$ and total active stationary user count $7$ for `fig1ProfileAssign`, together with the
departing user set $\{8, 9, 10\}$ of size $3$ and entering user set $\{11, 12, 13, 14\}$ of size
$4$. -/
theorem fig1_profile_counts :
    (profileUsers fig1ProfileAssign 0).card = 2 ∧
      (profileUsers fig1ProfileAssign 1).card = 3 ∧
      (profileUsers fig1ProfileAssign 2).card = 2 ∧
      (∑ p : Fin 3, (profileUsers fig1ProfileAssign p).card) = 7 ∧
      (Finset.Icc 8 10).card = 3 ∧
      (Finset.Icc 11 14).card = 4 := by
  decide

/-- Profile length distribution $\eta_1 = 5, \eta_2 = 3$ for the $2$-profile dynamic coded caching
illustration with $P = 2$, $\bar{t} = 1$, $\alpha = 4$, $\hat{\eta} = 4$, $Q = 2$, and $\beta = 3$.
-/
def fig2ProfileLengths : ℕ → ℕ
  | 1 => 5
  | 2 => 3
  | _ => 0

/-- Verification of the $2$-profile system configuration ($P = 2, \bar{t} = 1, \alpha = 4,
\hat{\eta} = 4, Q = 2, \beta = 3, \eta_1 = 5, \eta_2 = 3$): total users $K = 8$, CC users $K_M = 7$
($\delta_1 = 4, \delta_2 = 3$), UC users $K_U = 1$ (user $5$ served via unicasting), window counts
$\phi_1 = 4, \phi_2 = 3$, subpacket count $S_{\mathrm{A}} = 3$, and feasibility of
`Remark1Conditions`. -/
theorem fig2_system_verification :
    totalActiveUsers 2 fig2ProfileLengths = 8 ∧
      ccProfileLength 4 fig2ProfileLengths 1 = 4 ∧
      ccProfileLength 4 fig2ProfileLengths 2 = 3 ∧
      ccUsersCount 2 4 fig2ProfileLengths = 7 ∧
      ucUsersCount 2 4 fig2ProfileLengths = 1 ∧
      windowCountA 3 4 fig2ProfileLengths 1 = 4 ∧
      windowCountA 3 4 fig2ProfileLengths 2 = 3 ∧
      subpacketsPerMiniFileA 2 1 2 3 = 3 ∧
      Remark1Conditions 1 2 4 3 4 := by
  rw [Remark1Conditions_def]
  decide

end Papers.arxiv_2310_13298

end
