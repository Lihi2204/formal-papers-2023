module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dogan Kutay Pekcan, Ender Ayanoglu,
   "Achieving Optimum Received Power with Elementwise Updates in the Least Number of Steps for
   Discrete-Phase RISs", arXiv:2311.07686 (v1), https://arxiv.org/abs/2311.07686, DOI:
   https://doi.org/10.1109/OJCOMS.2024.3386559. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2311_07686.Defs

import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort

/-!
# Phase Reduction, Boundary Periodicity, and Elementwise Update Ordering

Boundary-angle periodicity and elementwise update ordering (`arXiv:2311.07686v1`).
Corresponds to `convergence.tex`, `Nsteps.tex`, `fewerthanNsteps.tex`, and `appendixb.tex`.

## Main declarations

- `reducedPhase`, `boundaryCircle_reducedPhase_eq`,
  `exists_boundaryCircle_eq_iff_reducedPhase_eq`: modulo-$\omega$ phase reduction (`Claim 2`).
- `sortedLambdas`, `activeElements`, `activeAtLambda`, `sortedGammas`, `equivClassR`,
  `splitCount`: sorted boundary angles, active element sets, and equivalence classes.
- `activeAtLambda_block_eq`, `activeAtLambda_periodicity`,
  `activeAtLambda_periodicity_distinct`: block ordering and $D$-periodicity (`Claim 1`).
- `arcPhaseAt`, `arcPhaseAt_step`, `cycLambda`, `arcSampleAngle`, `cascadedGain_add_const`,
  `norm_cascadedGain_add_const`, `cascadedGain_norm_period_D`: arc-walk shift invariance and
  $D$-periodicity of $|g_{c,l}|$.
- `updateOffset`, `firstBoundaryAfter`, `sortedUpdateOffsets`, `appendixb_order_eq`:
  elementwise update offset ordering (`Appendix`).
-/

public section
noncomputable section

namespace Papers.arxiv_2311_07686

open Complex Real

/-! ### Claim 2: Modulo-$\omega$ Phase Reduction -/

/-- Modulo-$\omega$ reduced phase $\gamma_n = \alpha_n \bmod (2\pi/K) \in [0, \omega)$. -/
def reducedPhase (K : ℕ) (α : ℝ) : ℝ := realMod (phaseStep K) α
theorem reducedPhase_def (K : ℕ) (α : ℝ) :
    reducedPhase K α = realMod (phaseStep K) α := by unfold reducedPhase; rfl
lemma reducedPhase_mem_Ico {K : ℕ} (hK : 0 < K) (α : ℝ) :
    reducedPhase K α ∈ Set.Ico 0 (phaseStep K) :=
  reducedPhase_def K α ▸ realMod_mem_Ico (phaseStep_pos hK) α
lemma reducedPhase_eq_self {K : ℕ} {α : ℝ} (h0 : 0 ≤ α) (hω : α < phaseStep K) :
    reducedPhase K α = α := reducedPhase_def K α ▸ realMod_eq_self h0 hω
@[simp] lemma reducedPhase_reducedPhase {K : ℕ} (hK : 0 < K) (α : ℝ) :
    reducedPhase K (reducedPhase K α) = reducedPhase K α :=
  reducedPhase_def K _ ▸ reducedPhase_def K α ▸ realMod_realMod (phaseStep_pos hK) α

private lemma getElem_congr_idx {α : Type*} {l : List α} {i j : ℕ} (h : i = j)
    (hi : i < l.length) (hj : j < l.length) : l[i]'hi = l[j]'hj := by subst h; rfl
private lemma pairwise_lt_eq_of_subset {L₁ L₂ : List ℝ} (h1 : L₁.Pairwise (· < ·))
    (h2 : L₂.Pairwise (· < ·)) (hsub : L₁.toFinset ⊆ L₂.toFinset)
    (hlen : L₂.length ≤ L₁.length) : L₁ = L₂ := by
  have hn1 := (h1.imp ne_of_lt).nodup; have hn2 := (h2.imp ne_of_lt).nodup
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ a b ↦ le_antisymm a b) (h1.imp le_of_lt)
    (h2.imp le_of_lt) (List.perm_of_nodup_nodup_toFinset_eq hn1 hn2 <|
      Finset.eq_of_subset_of_card_le hsub (by
        rwa [List.toFinset_card_of_nodup hn1, List.toFinset_card_of_nodup hn2]))
private lemma two_pi_eq_nat_mul_phaseStep {K : ℕ} (hK : 0 < K) :
    2 * Real.pi = (K : ℝ) * phaseStep K := by
  have : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'; rw [phaseStep_def]; field_simp
private lemma realMod_two_pi_eq_of_exp_eq {a b : ℝ} (h : Circle.exp a = Circle.exp b) :
    realMod (2 * Real.pi) a = realMod (2 * Real.pi) b := by
  obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.mp h; exact realMod_add_int_mul Real.two_pi_pos b m
private lemma exp_realMod_two_pi (a : ℝ) :
    Circle.exp (realMod (2 * Real.pi) a) = Circle.exp a := by
  rw [realMod_def, sub_eq_add_neg, Circle.exp_eq_exp]
  exact ⟨-⌊a / (2 * Real.pi)⌋, by push_cast; ring⟩
private lemma int_natMod_cast {K : ℕ} (hK : 0 < K) (d : ℤ) : ((d.natMod K : ℕ) : ℤ) = d % K :=
  Int.toNat_of_nonneg (Int.emod_nonneg d (Int.natCast_ne_zero.mpr hK.ne'))
private lemma boundaryCircle_eq_iff {K : ℕ} (hK : 0 < K) (α₁ α₂ : ℝ) (k₁ k₂ : ℤ) :
    boundaryCircle K α₁ k₁ = boundaryCircle K α₂ k₂ ↔
      ∃ m : ℤ, α₁ - α₂ = ((k₂ - k₁ + m * K : ℤ) : ℝ) * phaseStep K := by
  rw [boundaryCircle_def, boundaryCircle_def, Circle.exp_eq_exp]; refine exists_congr fun m ↦ ?_
  rw [boundaryAngle_def, boundaryAngle_def, two_pi_eq_nat_mul_phaseStep hK]
  push_cast; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
private lemma boundaryCircle_natMod {K : ℕ} (hK : 0 < K) (α : ℝ) (m : ℤ) :
    boundaryCircle K α ((m.natMod K : ℕ) : ℤ) = boundaryCircle K α m := by
  rw [boundaryCircle_eq_iff hK]; refine ⟨-(m / (K : ℤ)), ?_⟩
  have hz : ((m - ((m.natMod K : ℕ) : ℤ) + -(m / (K : ℤ)) * K : ℤ) : ℝ) = 0 := by
    exact_mod_cast (by rw [int_natMod_cast hK m]; linarith [Int.ediv_mul_add_emod m (K : ℤ)] :
      m - ((m.natMod K : ℕ) : ℤ) + -(m / (K : ℤ)) * K = 0)
  rw [sub_self, hz, zero_mul]

lemma boundaryCircle_fin_injective {K : ℕ} (hK : 0 < K) (α : ℝ) :
    Function.Injective (fun k : Fin K ↦ boundaryCircle K α (k : ℤ)) := fun k₁ k₂ h ↦ by
  obtain ⟨m, hm⟩ := (boundaryCircle_eq_iff hK α α k₁ k₂).mp h
  have hz : (k₂ : ℤ) - k₁ + m * K = 0 := by exact_mod_cast (mul_eq_zero.mp (by linarith :
    (((k₂ : ℤ) - k₁ + m * K : ℤ) : ℝ) * phaseStep K = 0)).resolve_right (phaseStep_pos hK).ne'
  have hm0 : m = 0 := by_contra fun hne ↦ by
    have := Int.ofNat_lt.mpr k₁.isLt; have := Int.ofNat_lt.mpr k₂.isLt
    rcases lt_or_gt_of_ne hne with _ | _ <;> nlinarith
  subst hm0; exact Fin.ext (by omega)

lemma exists_boundaryCircle_eq_iff_reducedPhase_eq {K : ℕ} (hK : 0 < K) (α₁ α₂ : ℝ) :
    (∃ k₁ k₂ : Fin K, boundaryCircle K α₁ (k₁ : ℤ) = boundaryCircle K α₂ (k₂ : ℤ)) ↔
      reducedPhase K α₁ = reducedPhase K α₂ := by
  rw [reducedPhase_def, reducedPhase_def, realMod_eq_iff_exists_int (phaseStep_pos hK)]
  refine ⟨fun ⟨k₁, k₂, h⟩ ↦ ?_, fun ⟨d, hd⟩ ↦ ⟨⟨0, hK⟩, ⟨d.natMod K, Int.natMod_lt hK.ne'⟩, ?_⟩⟩
  · obtain ⟨m, hm⟩ := (boundaryCircle_eq_iff hK α₁ α₂ k₁ k₂).mp h
    exact ⟨(k₂ : ℤ) - k₁ + m * K, by simpa using hm⟩
  · rw [boundaryCircle_natMod hK, boundaryCircle_eq_iff hK]
    exact ⟨0, by rw [hd]; push_cast; ring⟩

lemma boundaryCircle_set_eq_of_reducedPhase_eq {K : ℕ} (hK : 0 < K)
    {α₁ α₂ : ℝ} (h : reducedPhase K α₁ = reducedPhase K α₂) :
    Set.range (fun k : Fin K ↦ boundaryCircle K α₁ (k : ℤ)) =
      Set.range (fun k : Fin K ↦ boundaryCircle K α₂ (k : ℤ)) := by
  rw [reducedPhase_def, reducedPhase_def, realMod_eq_iff_exists_int (phaseStep_pos hK)] at h
  obtain ⟨d, _⟩ := h; ext z; simp only [Set.mem_range]
  refine ⟨fun ⟨k₁, hk⟩ ↦ ⟨⟨((k₁ : ℤ) + d).natMod K, Int.natMod_lt hK.ne'⟩, ?_⟩,
    fun ⟨k₂, hk⟩ ↦ ⟨⟨((k₂ : ℤ) - d).natMod K, Int.natMod_lt hK.ne'⟩, ?_⟩⟩ <;>
    · rw [← hk, boundaryCircle_natMod hK, boundaryCircle_eq_iff hK]
      exact ⟨0, by push_cast; linarith⟩

lemma boundaryCircle_reducedPhase_eq {K : ℕ} (hK : 0 < K) (α : ℝ) :
    Set.range (fun k : Fin K ↦ boundaryCircle K α (k : ℤ)) =
      Set.range (fun k : Fin K ↦ boundaryCircle K (reducedPhase K α) (k : ℤ)) :=
  boundaryCircle_set_eq_of_reducedPhase_eq hK (reducedPhase_reducedPhase hK α).symm

/-! ### Boundary Angles, Active Sets, and Equivalence Classes -/

/-- Set of distinct boundary angles $\lambda_l \in [0, 2\pi)$ of all $s_{nk}$. -/
def boundaryAnglesSet {N : ℕ} (K : ℕ) (α : Fin N → ℝ) : Finset ℝ :=
  Finset.univ.image fun p : Fin N × Fin K ↦ realMod (2 * Real.pi) (boundaryAngle K (α p.1) p.2)
theorem boundaryAnglesSet_def {N : ℕ} (K : ℕ) (α : Fin N → ℝ) : boundaryAnglesSet K α =
    Finset.univ.image fun p : Fin N × Fin K ↦
      realMod (2 * Real.pi) (boundaryAngle K (α p.1) p.2) := by unfold boundaryAnglesSet; rfl
/-- Sorted ascending list $0 \le \lambda_0 < \lambda_1 < \cdots < \lambda_{L-1} < 2\pi$. -/
def sortedLambdas {N : ℕ} (K : ℕ) (α : Fin N → ℝ) : List ℝ :=
  (boundaryAnglesSet K α).sort (· ≤ ·)
theorem sortedLambdas_def {N : ℕ} (K : ℕ) (α : Fin N → ℝ) :
    sortedLambdas K α = (boundaryAnglesSet K α).sort (· ≤ ·) := by unfold sortedLambdas; rfl
lemma mem_sortedLambdas {N : ℕ} (K : ℕ) (α : Fin N → ℝ) {x : ℝ} :
    x ∈ sortedLambdas K α ↔ x ∈ boundaryAnglesSet K α :=
  sortedLambdas_def K α ▸ Finset.mem_sort (· ≤ ·)
lemma sortedLambdas_strictMono {N : ℕ} (K : ℕ) (α : Fin N → ℝ) :
    StrictMono (fun i : Fin (sortedLambdas K α).length ↦ (sortedLambdas K α)[i]) :=
  fun i j hij ↦ List.pairwise_iff_getElem.mp
    (by rw [sortedLambdas_def]; exact (Finset.sortedLT_sort _).pairwise) i j i.isLt j.isLt hij
lemma mem_boundaryAnglesSet_Ico {N : ℕ} (K : ℕ) (α : Fin N → ℝ) {x : ℝ}
    (hx : x ∈ boundaryAnglesSet K α) : x ∈ Set.Ico 0 (2 * Real.pi) := by
  rw [boundaryAnglesSet_def, Finset.mem_image] at hx
  obtain ⟨_, _, rfl⟩ := hx; exact realMod_mem_Ico Real.two_pi_pos _
/-- Active element set $\mathcal{N}(z) = \{ n \mid \exists k,\ s_{nk} = z \}$ on `Circle`. -/
def activeElements {N : ℕ} (K : ℕ) (α : Fin N → ℝ) (z : Circle) : Finset (Fin N) :=
  @Finset.filter (Fin N) (fun n ↦ ∃ k : Fin K, boundaryCircle K (α n) (k : ℤ) = z)
    (Classical.decPred _) Finset.univ
@[simp] lemma mem_activeElements {N : ℕ} (K : ℕ) (α : Fin N → ℝ) (z : Circle) (n : Fin N) :
    n ∈ activeElements K α z ↔ ∃ k : Fin K, boundaryCircle K (α n) (k : ℤ) = z := by
  unfold activeElements; simp
/-- Active element set $\mathcal{N}(\lambda) = \mathcal{N}(e^{j\lambda})$ at angle $\lambda$. -/
def activeAtLambda {N : ℕ} (K : ℕ) (α : Fin N → ℝ) (lam : ℝ) : Finset (Fin N) :=
  activeElements K α (Circle.exp lam)
theorem activeAtLambda_def {N : ℕ} (K : ℕ) (α : Fin N → ℝ) (lam : ℝ) :
    activeAtLambda K α lam = activeElements K α (Circle.exp lam) := by unfold activeAtLambda; rfl
@[simp] lemma mem_activeAtLambda {N : ℕ} (K : ℕ) (α : Fin N → ℝ) (lam : ℝ) (n : Fin N) :
    n ∈ activeAtLambda K α lam ↔
      ∃ k : Fin K, boundaryCircle K (α n) (k : ℤ) = Circle.exp lam := by
  rw [activeAtLambda_def, mem_activeElements]
/-- Set of distinct reduced channel phases $\gamma_m \in [0, 2\pi / K)$. -/
def reducedClasses {N : ℕ} (K : ℕ) (α : Fin N → ℝ) : Finset ℝ :=
  Finset.univ.image (fun n ↦ reducedPhase K (α n))
theorem reducedClasses_def {N : ℕ} (K : ℕ) (α : Fin N → ℝ) :
    reducedClasses K α = Finset.univ.image (fun n ↦ reducedPhase K (α n)) := by
  unfold reducedClasses; rfl
lemma mem_reducedClasses_Ico {N K : ℕ} (hK : 0 < K) (α : Fin N → ℝ) {γ : ℝ}
    (hγ : γ ∈ reducedClasses K α) : γ ∈ Set.Ico 0 (phaseStep K) := by
  rw [reducedClasses_def, Finset.mem_image] at hγ
  obtain ⟨n, _, rfl⟩ := hγ; exact reducedPhase_mem_Ico hK (α n)
/-- Sorted ascending list $0 \le \gamma_0 < \gamma_1 < \cdots < \gamma_{D-1} < 2\pi / K$. -/
def sortedGammas {N : ℕ} (K : ℕ) (α : Fin N → ℝ) : List ℝ := (reducedClasses K α).sort (· ≤ ·)
theorem sortedGammas_def {N : ℕ} (K : ℕ) (α : Fin N → ℝ) :
    sortedGammas K α = (reducedClasses K α).sort (· ≤ ·) := by unfold sortedGammas; rfl
lemma mem_sortedGammas {N : ℕ} (K : ℕ) (α : Fin N → ℝ) {γ : ℝ} :
    γ ∈ sortedGammas K α ↔ γ ∈ reducedClasses K α :=
  sortedGammas_def K α ▸ Finset.mem_sort (· ≤ ·)
lemma sortedGammas_strictMono {N : ℕ} (K : ℕ) (α : Fin N → ℝ) :
    StrictMono (fun i : Fin (sortedGammas K α).length ↦ (sortedGammas K α)[i]) :=
  fun i j hij ↦ List.pairwise_iff_getElem.mp
    (by rw [sortedGammas_def]; exact (Finset.sortedLT_sort _).pairwise) i j i.isLt j.isLt hij
/-- Equivalence class $\mathcal{R}(\gamma) = \{ n \mid \gamma_n = \gamma \}$ sharing $\gamma$. -/
def equivClassR {N : ℕ} (K : ℕ) (α : Fin N → ℝ) (γ : ℝ) : Finset (Fin N) :=
  Finset.univ.filter (fun n ↦ reducedPhase K (α n) = γ)
@[simp] lemma mem_equivClassR {N : ℕ} (K : ℕ) (α : Fin N → ℝ) (γ : ℝ) (n : Fin N) :
    n ∈ equivClassR K α γ ↔ reducedPhase K (α n) = γ := by unfold equivClassR; simp
lemma equivClassR_nonempty_of_mem {N : ℕ} (K : ℕ) (α : Fin N → ℝ) {γ : ℝ}
    (hγ : γ ∈ reducedClasses K α) : (equivClassR K α γ).Nonempty := by
  rw [reducedClasses_def, Finset.mem_image] at hγ
  obtain ⟨n, _, rfl⟩ := hγ; exact ⟨n, (mem_equivClassR K α _ n).mpr rfl⟩
lemma equivClassR_pairwiseDisjoint {N : ℕ} (K : ℕ) (α : Fin N → ℝ) :
    (reducedClasses K α : Set ℝ).PairwiseDisjoint (equivClassR K α) := fun _ _ _ _ hne ↦ by
  rw [Function.onFun, Finset.disjoint_left]; intro n h1 h2
  rw [mem_equivClassR] at h1 h2; exact hne (h1.symm.trans h2)
lemma biUnion_equivClassR {N : ℕ} (K : ℕ) (α : Fin N → ℝ) :
    (reducedClasses K α).biUnion (equivClassR K α) = Finset.univ := by
  ext n; simp only [Finset.mem_biUnion, mem_equivClassR, Finset.mem_univ, iff_true]
  exact ⟨reducedPhase K (α n),
    by rw [reducedClasses_def]; exact Finset.mem_image_of_mem _ (Finset.mem_univ n), rfl⟩

lemma activeElements_boundaryCircle_int {N K : ℕ} (hK : 0 < K) (α : Fin N → ℝ)
    {γ : ℝ} (hγ : γ ∈ reducedClasses K α) (k : ℤ) :
    activeElements K α (boundaryCircle K γ k) = equivClassR K α γ := by
  classical
  have ⟨h0, hω⟩ := mem_reducedClasses_Ico hK α hγ; have hγr := reducedPhase_eq_self h0 hω
  let k₀ : Fin K := ⟨k.natMod K, Int.natMod_lt hK.ne'⟩
  rw [← boundaryCircle_natMod hK γ k]; ext n; rw [mem_activeElements, mem_equivClassR]
  refine ⟨fun ⟨k₁, hk₁⟩ ↦ by
    rw [← hγr, ← exists_boundaryCircle_eq_iff_reducedPhase_eq hK]; exact ⟨k₁, k₀, hk₁⟩,
    fun hn ↦ Set.mem_range.mp <|
      (boundaryCircle_set_eq_of_reducedPhase_eq hK (hn.trans hγr.symm)).symm ▸
        Set.mem_range_self k₀⟩
lemma activeAtLambda_eq_equivClassR {N K : ℕ} (hK : 0 < K) (α : Fin N → ℝ)
    {z : Circle} {γ : ℝ} (hγ : γ ∈ reducedClasses K α) {k : Fin K}
    (hz : z = boundaryCircle K γ (k : ℤ)) : activeElements K α z = equivClassR K α γ :=
  hz ▸ activeElements_boundaryCircle_int hK α hγ (k : ℤ)

private lemma boundaryAnglesSet_eq_image_reducedClasses {N K : ℕ} (hK : 0 < K) (α : Fin N → ℝ) :
    boundaryAnglesSet K α = ((reducedClasses K α) ×ˢ (Finset.univ : Finset (Fin K))).image
      (fun p : ℝ × Fin K ↦ realMod (2 * Real.pi) (boundaryAngle K p.1 (p.2 : ℤ))) := by
  classical
  ext x; simp only [boundaryAnglesSet_def, Finset.mem_image, Finset.mem_univ, Finset.mem_product,
    true_and, and_true, Prod.exists]; constructor
  · rintro ⟨n, k, rfl⟩
    obtain ⟨j, hj⟩ := Set.mem_range.mp <|
      boundaryCircle_reducedPhase_eq hK (α n) ▸ Set.mem_range_self k
    exact ⟨reducedPhase K (α n), j,
      (by rw [reducedClasses_def]; exact Finset.mem_image_of_mem _ (Finset.mem_univ n)),
      realMod_two_pi_eq_of_exp_eq (by simpa [boundaryCircle_def] using hj)⟩
  · rintro ⟨γ, j, hγ, rfl⟩
    obtain ⟨n, hn⟩ := equivClassR_nonempty_of_mem K α hγ; rw [mem_equivClassR] at hn
    obtain ⟨k, hk⟩ := Set.mem_range.mp <| (boundaryCircle_reducedPhase_eq hK (α n) ▸ hn ▸
      Set.mem_range_self j : boundaryCircle K γ (j : ℤ) ∈
        Set.range (fun k : Fin K ↦ boundaryCircle K (α n) (k : ℤ)))
    exact ⟨n, k, realMod_two_pi_eq_of_exp_eq (by simpa [boundaryCircle_def] using hk)⟩

lemma sortedLambdas_length {N K : ℕ} (hK : 0 < K) (α : Fin N → ℝ) :
    (sortedLambdas K α).length = (sortedGammas K α).length * K := by
  rw [sortedLambdas_def, sortedGammas_def, Finset.length_sort, Finset.length_sort,
    boundaryAnglesSet_eq_image_reducedClasses hK α, Finset.card_image_of_injOn,
    Finset.card_product, Finset.card_univ, Fintype.card_fin]
  rintro ⟨γ₁, k₁⟩ h1 ⟨γ₂, k₂⟩ h2 hEq
  simp only [Finset.coe_product, Finset.coe_univ, Set.mem_prod, Finset.mem_coe, Set.mem_univ,
    and_true] at h1 h2
  have hexp : boundaryCircle K γ₁ (k₁ : ℤ) = boundaryCircle K γ₂ (k₂ : ℤ) := by
    rw [boundaryCircle_def, boundaryCircle_def, ← exp_realMod_two_pi (boundaryAngle K γ₁ k₁),
      ← exp_realMod_two_pi (boundaryAngle K γ₂ k₂)]; exact congrArg Circle.exp hEq
  have hm₁ := mem_reducedClasses_Ico hK α h1; have hm₂ := mem_reducedClasses_Ico hK α h2
  have hγ : γ₁ = γ₂ := by
    have := (exists_boundaryCircle_eq_iff_reducedPhase_eq hK γ₁ γ₂).mp ⟨k₁, k₂, hexp⟩
    rwa [reducedPhase_eq_self hm₁.1 hm₁.2, reducedPhase_eq_self hm₂.1 hm₂.2] at this
  subst hγ; cases boundaryCircle_fin_injective hK γ₁ hexp; rfl

lemma activeElements_card_le_one_iff {N K : ℕ} (hK : 0 < K) (α : Fin N → ℝ) :
    (∀ z : Circle, (activeElements K α z).card ≤ 1) ↔
      (∀ n₁ n₂ : Fin N, n₁ ≠ n₂ → reducedPhase K (α n₁) ≠ reducedPhase K (α n₂)) := by
  classical
  refine ⟨fun hc n₁ n₂ hne heq ↦ ?_, fun hinj z ↦ Finset.card_le_one.mpr fun n₁ h1 n₂ h2 ↦ ?_⟩
  · let z := boundaryCircle K (α n₁) ((⟨0, hK⟩ : Fin K) : ℤ)
    obtain ⟨k₂, hk₂⟩ := Set.mem_range.mp <| (boundaryCircle_set_eq_of_reducedPhase_eq hK
      heq) ▸ Set.mem_range_self (⟨0, hK⟩ : Fin K)
    exact hne (Finset.card_le_one.mp (hc z) n₁ ((mem_activeElements ..).mpr ⟨_, rfl⟩) n₂
      ((mem_activeElements ..).mpr ⟨k₂, hk₂⟩))
  · obtain ⟨k₁, hk₁⟩ := (mem_activeElements ..).mp h1
    obtain ⟨k₂, hk₂⟩ := (mem_activeElements ..).mp h2
    exact by_contra fun hne ↦ hinj n₁ n₂ hne
      ((exists_boundaryCircle_eq_iff_reducedPhase_eq hK (α n₁) (α n₂)).mp
        ⟨k₁, k₂, hk₁.trans hk₂.symm⟩)

lemma sortedGammas_length_distinct {N : ℕ} (K : ℕ) (α : Fin N → ℝ)
    (hdist : ∀ n₁ n₂ : Fin N, n₁ ≠ n₂ → reducedPhase K (α n₁) ≠ reducedPhase K (α n₂)) :
    (sortedGammas K α).length = N := by
  rw [sortedGammas_def, Finset.length_sort, reducedClasses_def, Finset.card_image_of_injective]
  · simp
  · exact fun _ _ heq ↦ by_contra fun hne ↦ hdist _ _ hne heq
lemma sortedLambdas_length_distinct {N K : ℕ} (hK : 0 < K) (α : Fin N → ℝ)
    (hdist : ∀ n₁ n₂ : Fin N, n₁ ≠ n₂ → reducedPhase K (α n₁) ≠ reducedPhase K (α n₂)) :
    (sortedLambdas K α).length = N * K := by
  rw [sortedLambdas_length hK, sortedGammas_length_distinct K α hdist]
private lemma sortedLambdas_length_pos {N K : ℕ} (hK : 0 < K) (hN : 0 < N) (α : Fin N → ℝ) :
    0 < (sortedLambdas K α).length := by
  rw [sortedLambdas_length hK, sortedGammas_def, Finset.length_sort, reducedClasses_def]
  exact Nat.mul_pos (Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _
    (Finset.mem_univ ⟨0, hN⟩)⟩) hK

/-! ### Claim 1: Block Structure and Periodicity of Active Sets -/

lemma activeAtLambda_add_phaseStep {N K : ℕ} (hK : 0 < K) (α : Fin N → ℝ) (lam : ℝ) :
    activeAtLambda K α (lam + phaseStep K) = activeAtLambda K α lam := by
  ext n; simp only [mem_activeAtLambda]; constructor
  · rintro ⟨k, hk⟩; obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (boundaryCircle_def K (α n) k ▸ hk)
    refine ⟨⟨((k : ℤ) - 1).natMod K, Int.natMod_lt hK.ne'⟩, ?_⟩
    rw [boundaryCircle_natMod hK, boundaryCircle_def, Circle.exp_eq_exp]
    exact ⟨m, by rw [boundaryAngle_def] at hm ⊢; push_cast at hm ⊢; linarith⟩
  · rintro ⟨k, hk⟩; refine ⟨⟨((k : ℤ) + 1).natMod K, Int.natMod_lt hK.ne'⟩, ?_⟩
    rw [boundaryCircle_natMod hK, boundaryCircle_def, Circle.exp_add, ← hk, boundaryCircle_def,
      ← Circle.exp_add]; congr 1; rw [boundaryAngle_def, boundaryAngle_def]; push_cast; ring

lemma sortedLambdas_add_phaseStep {N K : ℕ} (hK : 0 < K) (α : Fin N → ℝ) {lam : ℝ}
    (hlam : lam ∈ sortedLambdas K α) :
    realMod (2 * Real.pi) (lam + phaseStep K) ∈ sortedLambdas K α ∧
      activeAtLambda K α (lam + phaseStep K) = activeAtLambda K α lam := by
  refine ⟨?_, activeAtLambda_add_phaseStep hK α lam⟩
  rw [mem_sortedLambdas, boundaryAnglesSet_def, Finset.mem_image] at hlam ⊢
  obtain ⟨⟨n, k⟩, _, rfl⟩ := hlam
  refine ⟨(n, ⟨((k : ℤ) + 1).natMod K, Int.natMod_lt hK.ne'⟩), Finset.mem_univ _,
    realMod_two_pi_eq_of_exp_eq ?_⟩
  rw [← boundaryCircle_def, boundaryCircle_natMod hK, boundaryCircle_def, Circle.exp_add,
    exp_realMod_two_pi, ← Circle.exp_add]; congr 1; rw [boundaryAngle_def, boundaryAngle_def]
  push_cast; ring

/-- Number $i \in \{0, \dots, D\}$ of reduced phases $\gamma_m \ge \pi/K$ (Case 0 is $i = 0$). -/
def splitCount {N : ℕ} (K : ℕ) (α : Fin N → ℝ) : ℕ :=
  ((reducedClasses K α).filter (fun γ ↦ Real.pi / K ≤ γ)).card
theorem splitCount_def {N : ℕ} (K : ℕ) (α : Fin N → ℝ) : splitCount K α =
    ((reducedClasses K α).filter (fun γ ↦ Real.pi / K ≤ γ)).card := by unfold splitCount; rfl
lemma splitCount_le {N : ℕ} (K : ℕ) (α : Fin N → ℝ) :
    splitCount K α ≤ (sortedGammas K α).length := by
  rw [splitCount_def, sortedGammas_def, Finset.length_sort]; exact Finset.card_filter_le _ _
private lemma splitCount_eq_zero_of_lt {N : ℕ} (K : ℕ) (α : Fin N → ℝ)
    (h0 : ∀ γ ∈ reducedClasses K α, γ < Real.pi / K) : splitCount K α = 0 := by
  rw [splitCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun γ hγ ↦ not_le.mpr (h0 γ hγ)

private lemma sortedGammas_lt_split_iff {N : ℕ} (K : ℕ) (α : Fin N → ℝ)
    {m : ℕ} (hm : m < (sortedGammas K α).length) :
    (sortedGammas K α)[m] < Real.pi / K ↔ m < (sortedGammas K α).length - splitCount K α := by
  let D := (sortedGammas K α).length
  let T := Finset.univ.filter (fun j : Fin D ↦ Real.pi / K ≤ (sortedGammas K α)[j])
  have hT : T.card = splitCount K α := by
    rw [splitCount_def]; refine Finset.card_bij (fun j _ ↦ (sortedGammas K α)[j])
      (fun j hj ↦ Finset.mem_filter.mpr ⟨(mem_sortedGammas K α).mp (List.getElem_mem _),
        (Finset.mem_filter.mp hj).2⟩) (fun _ _ _ _ h ↦ (sortedGammas_strictMono K α).injective h)
      (fun γ hγ ↦ let ⟨h1, h2⟩ := Finset.mem_filter.mp hγ
        let ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp ((mem_sortedGammas K α).mpr h1)
        ⟨⟨j, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjeq ▸ h2⟩, hjeq⟩)
  refine ⟨fun hlt ↦ ?_, fun hmlt ↦ by_contra fun hle ↦ ?_⟩
  · have hc := Finset.card_le_card (show T ⊆ Finset.Ioi ⟨m, hm⟩ from fun j hj ↦
      Finset.mem_Ioi.mpr ((sortedGammas_strictMono K α).lt_iff_lt.mp
        (lt_of_lt_of_le hlt (Finset.mem_filter.mp hj).2)))
    rw [Fin.card_Ioi, hT] at hc; dsimp only [D] at hc; omega
  · have hc := Finset.card_le_card (show Finset.Ici ⟨m, hm⟩ ⊆ T from fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (not_lt.mp hle)
        ((sortedGammas_strictMono K α).monotone (Finset.mem_Ici.mp hj))⟩)
    rw [Fin.card_Ici, hT] at hc; dsimp only [D] at hc; omega

private def blockIdx {N : ℕ} (K : ℕ) (α : Fin N → ℝ)
    (r : Fin (sortedGammas K α).length) : Fin (sortedGammas K α).length :=
  ⟨((r : ℕ) + ((sortedGammas K α).length - splitCount K α)) % (sortedGammas K α).length,
    Nat.mod_lt _ (Fin.pos r)⟩
private lemma blockIdx_val {N : ℕ} (K : ℕ) (α : Fin N → ℝ) (r : Fin (sortedGammas K α).length) :
    (blockIdx K α r : ℕ) = if (r : ℕ) < splitCount K α then
      (r : ℕ) + ((sortedGammas K α).length - splitCount K α) else (r : ℕ) - splitCount K α := by
  have := splitCount_le K α; have := r.isLt; split_ifs with hr
  · exact Nat.mod_eq_of_lt (by omega)
  · have h : (r : ℕ) + ((sortedGammas K α).length - splitCount K α) =
        ((r : ℕ) - splitCount K α) + (sortedGammas K α).length := by omega
    simp only [blockIdx, h, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
private def blockVal {N : ℕ} (K : ℕ) (α : Fin N → ℝ) (b : Fin K)
    (r : Fin (sortedGammas K α).length) : ℝ :=
  (sortedGammas K α)[(blockIdx K α r : ℕ)]'(blockIdx K α r).isLt +
    ((b : ℝ) + (if (r : ℕ) < splitCount K α then -1 / 2 else 1 / 2)) * phaseStep K
private lemma blockVal_bounds {N K : ℕ} (hK : 0 < K) (α : Fin N → ℝ)
    (b : Fin K) (r : Fin (sortedGammas K α).length) :
    (2 * (b : ℝ) + if (r : ℕ) < splitCount K α then 0 else 1) * (Real.pi / K) ≤
        blockVal K α b r ∧ blockVal K α b r <
        (2 * (b : ℝ) + if (r : ℕ) < splitCount K α then 1 else 2) * (Real.pi / K) := by
  have hpiK : phaseStep K = 2 * (Real.pi / K) := by rw [phaseStep_def]; ring
  have ⟨hI0, hIω⟩ := mem_reducedClasses_Ico hK α ((mem_sortedGammas K α).mp (List.getElem_mem
    (blockIdx K α r).isLt))
  rw [hpiK] at hIω; have hbi := blockIdx_val K α r; unfold blockVal; split_ifs at hbi ⊢ with hr
  · have := not_lt.mp ((sortedGammas_lt_split_iff K α (blockIdx K α r).isLt).not.mpr (by omega))
    rw [hpiK]; constructor <;> linarith
  · have := splitCount_le K α
    have := (sortedGammas_lt_split_iff K α (blockIdx K α r).isLt).mpr (by omega)
    rw [hpiK]; constructor <;> linarith

private lemma blockSeq_strictMono {N K : ℕ} (hK : 0 < K) (α : Fin N → ℝ) :
    StrictMono (fun l : Fin (K * (sortedGammas K α).length) ↦
      let D := (sortedGammas K α).length
      have hD : 0 < D := Nat.pos_of_ne_zero fun h0 ↦ by have := l.isLt; simp [D, h0] at this
      blockVal K α ⟨(l : ℕ) / D, Nat.div_lt_of_lt_mul (mul_comm K D ▸ l.isLt)⟩
        ⟨(l : ℕ) % D, Nat.mod_lt _ hD⟩) := fun l₁ l₂ hlt ↦ by
  let D := (sortedGammas K α).length
  have hD : 0 < D := Nat.pos_of_ne_zero fun h0 ↦ by have := l₁.isLt; simp [D, h0] at this
  let b₁ : Fin K := ⟨(l₁ : ℕ) / D, Nat.div_lt_of_lt_mul (mul_comm K D ▸ l₁.isLt)⟩
  let r₁ : Fin D := ⟨(l₁ : ℕ) % D, Nat.mod_lt _ hD⟩
  let b₂ : Fin K := ⟨(l₂ : ℕ) / D, Nat.div_lt_of_lt_mul (mul_comm K D ▸ l₂.isLt)⟩
  let r₂ : Fin D := ⟨(l₂ : ℕ) % D, Nat.mod_lt _ hD⟩
  change blockVal K α b₁ r₁ < blockVal K α b₂ r₂
  have h1 := blockVal_bounds hK α b₁ r₁; have h2 := blockVal_bounds hK α b₂ r₂
  have hpi : 0 < Real.pi / K := div_pos Real.pi_pos (Nat.cast_pos.mpr hK)
  rcases eq_or_lt_of_le (Nat.div_le_div_right (Fin.mk_lt_mk.mp hlt).le :
      (b₁ : ℕ) ≤ (b₂ : ℕ)) with hb | hb
  · have hr : (r₁ : ℕ) < (r₂ : ℕ) := by
      have hm1 := Nat.div_add_mod (l₁ : ℕ) D; have hm2 := Nat.div_add_mod (l₂ : ℕ) D
      rw [show (l₁ : ℕ) / D = (l₂ : ℕ) / D from hb] at hm1; dsimp only [r₁, r₂]; omega
    have hbf : b₁ = b₂ := Fin.ext hb; rw [hbf] at h1 ⊢
    by_cases h12 : (r₁ : ℕ) < splitCount K α ∧ ¬ (r₂ : ℕ) < splitCount K α
    · simp only [h12.1, h12.2, ↓reduceIte] at h1 h2; linarith
    · have hiff : ((r₁ : ℕ) < splitCount K α) ↔ ((r₂ : ℕ) < splitCount K α) :=
        ⟨fun h ↦ by_contra fun hn ↦ h12 ⟨h, hn⟩, fun h ↦ by_contra fun hn ↦ by omega⟩
      have hbi : (blockIdx K α r₁ : ℕ) < (blockIdx K α r₂ : ℕ) := by
        rw [blockIdx_val, blockIdx_val]; split_ifs <;> omega
      have hγ := sortedGammas_strictMono K α (Fin.lt_def.mpr hbi)
      unfold blockVal; simp only [hiff, Fin.getElem_fin] at hγ ⊢; split_ifs <;> linarith
  · have hb_le : (b₁ : ℝ) + 1 ≤ (b₂ : ℝ) := by exact_mod_cast hb
    split_ifs at h1 h2 <;> nlinarith

private lemma blockVal_mem_boundaryAnglesSet {N K : ℕ} (hK : 0 < K) (α : Fin N → ℝ)
    (b : Fin K) (r : Fin (sortedGammas K α).length) :
    blockVal K α b r ∈ boundaryAnglesSet K α := by
  have hbounds := blockVal_bounds hK α b r
  have hpi : 0 < Real.pi / K := div_pos Real.pi_pos (Nat.cast_pos.mpr hK)
  have hb_le : (b : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast b.isLt
  have htwo : 2 * (K : ℝ) * (Real.pi / K) = 2 * Real.pi := by
    have : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'; field_simp
  have hIco : blockVal K α b r ∈ Set.Ico 0 (2 * Real.pi) :=
    ⟨le_trans (by split_ifs <;> positivity) hbounds.1,
      (lt_of_lt_of_le hbounds.2 (by split_ifs <;> nlinarith)).trans_eq htwo⟩
  rw [boundaryAnglesSet_eq_image_reducedClasses hK α, Finset.mem_image]
  let k' : Fin K := if (r : ℕ) < splitCount K α then b else
    ⟨((b : ℤ) + 1).natMod K, Int.natMod_lt hK.ne'⟩
  refine ⟨((sortedGammas K α)[(blockIdx K α r : ℕ)]'(blockIdx K α r).isLt, k'),
    Finset.mem_product.mpr ⟨(mem_sortedGammas K α).mp (List.getElem_mem _), Finset.mem_univ _⟩,
    ?_⟩
  rw [← realMod_eq_self hIco.1 hIco.2]; apply realMod_two_pi_eq_of_exp_eq
  rw [← boundaryCircle_def]; unfold blockVal; dsimp only [k']; split_ifs
  · rw [boundaryCircle_def, boundaryAngle_def]; congr 1; push_cast; ring
  · rw [boundaryCircle_natMod hK, boundaryCircle_def, boundaryAngle_def]; congr 1; push_cast; ring

private lemma sortedLambdas_getElem_blockVal {N K : ℕ} (hK : 0 < K) (α : Fin N → ℝ)
    (b : Fin K) (r : Fin (sortedGammas K α).length) :
    (sortedLambdas K α)[(b : ℕ) * (sortedGammas K α).length + (r : ℕ)]'(by
      rw [sortedLambdas_length hK]; nlinarith [b.isLt, r.isLt]) = blockVal K α b r := by
  let D := (sortedGammas K α).length
  let f : Fin (K * D) → ℝ := fun l ↦
    have hD : 0 < D := Nat.pos_of_ne_zero fun h0 ↦ by have := l.isLt; simp [D, h0] at this
    blockVal K α ⟨(l : ℕ) / D, Nat.div_lt_of_lt_mul (mul_comm K D ▸ l.isLt)⟩
      ⟨(l : ℕ) % D, Nat.mod_lt _ hD⟩
  have hsort : sortedLambdas K α = List.ofFn f := by
    rw [sortedLambdas_def]
    refine (pairwise_lt_eq_of_subset (List.pairwise_ofFn.mpr (blockSeq_strictMono hK α))
      (Finset.sortedLT_sort _).pairwise ?_ ?_).symm
    · rw [Finset.sort_toFinset]; intro x hx
      obtain ⟨l, rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hx)
      exact blockVal_mem_boundaryAnglesSet hK α _ _
    · rw [Finset.length_sort, List.length_ofFn, ← Finset.length_sort (· ≤ ·),
        ← sortedLambdas_def, sortedLambdas_length hK, mul_comm]
  have hdiv : ((b : ℕ) * D + (r : ℕ)) / D = (b : ℕ) := by
    rw [mul_comm, add_comm, Nat.add_mul_div_left _ _ (Fin.pos r), Nat.div_eq_of_lt r.isLt,
      zero_add]
  have hmod : ((b : ℕ) * D + (r : ℕ)) % D = (r : ℕ) := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  simp_rw [hsort, List.getElem_ofFn, f]
  congr 1 <;> first | exact Fin.ext hdiv | exact Fin.ext hmod

theorem sortedLambdas_block_eq {N K : ℕ} (hK : 0 < K) (α : Fin N → ℝ)
    (b : Fin K) (r : Fin (sortedGammas K α).length) :
    (sortedLambdas K α)[(b : ℕ) * (sortedGammas K α).length + (r : ℕ)]'(by
      rw [sortedLambdas_length hK]; nlinarith [b.isLt, r.isLt]) =
      if hr : (r : ℕ) < splitCount K α then
        (sortedGammas K α)[(r : ℕ) + ((sortedGammas K α).length - splitCount K α)]'(by
          have := splitCount_le K α; omega) + ((b : ℝ) - 1 / 2) * phaseStep K
      else (sortedGammas K α)[(r : ℕ) - splitCount K α]'(by have := r.isLt; omega) +
        ((b : ℝ) + 1 / 2) * phaseStep K := by
  rw [sortedLambdas_getElem_blockVal hK α b r]; have hbi := blockIdx_val K α r; unfold blockVal
  split_ifs at hbi ⊢ with hr
  · rw [getElem_congr_idx hbi _ (by have := splitCount_le K α; omega)]; ring
  · rw [getElem_congr_idx hbi _ (by have := r.isLt; omega)]

theorem activeAtLambda_block_eq {N K : ℕ} (hK : 0 < K) (α : Fin N → ℝ)
    (b : Fin K) (r : Fin (sortedGammas K α).length) :
    activeAtLambda K α ((sortedLambdas K α)[(b : ℕ) * (sortedGammas K α).length + (r : ℕ)]'(by
      rw [sortedLambdas_length hK]; nlinarith [b.isLt, r.isLt])) =
      equivClassR K α ((sortedGammas K α)[
        ((r : ℕ) + ((sortedGammas K α).length - splitCount K α)) %
          (sortedGammas K α).length]'(Nat.mod_lt _ (Fin.pos r))) := by
  rw [sortedLambdas_getElem_blockVal hK α b r, activeAtLambda_def]
  have hmem : (sortedGammas K α)[(blockIdx K α r : ℕ)]'(blockIdx K α r).isLt ∈
      reducedClasses K α := (mem_sortedGammas K α).mp (List.getElem_mem _)
  change activeElements K α (Circle.exp (blockVal K α b r)) =
    equivClassR K α ((sortedGammas K α)[(blockIdx K α r : ℕ)]'(blockIdx K α r).isLt)
  rw [show Circle.exp (blockVal K α b r) = boundaryCircle K
      ((sortedGammas K α)[(blockIdx K α r : ℕ)]'(blockIdx K α r).isLt)
      (if (r : ℕ) < splitCount K α then (b : ℤ) else (b : ℤ) + 1) by
    unfold blockVal; split_ifs <;>
      · rw [boundaryCircle_def, boundaryAngle_def]; congr 1; push_cast; ring]
  exact activeElements_boundaryCircle_int hK α hmem _

lemma sortedLambdas_case_zero {N K : ℕ} (hK : 0 < K) (α : Fin N → ℝ)
    (h0 : ∀ γ ∈ reducedClasses K α, γ < Real.pi / K)
    (b : Fin K) (r : Fin (sortedGammas K α).length) :
    (sortedLambdas K α)[(b : ℕ) * (sortedGammas K α).length + (r : ℕ)]'(by
      rw [sortedLambdas_length hK]; nlinarith [b.isLt, r.isLt]) =
      (sortedGammas K α)[r] + ((b : ℝ) + 1 / 2) * phaseStep K := by
  rw [sortedLambdas_block_eq hK α b r]; simp [splitCount_eq_zero_of_lt K α h0]

lemma activeAtLambda_case_zero {N K : ℕ} (hK : 0 < K) (α : Fin N → ℝ)
    (h0 : ∀ γ ∈ reducedClasses K α, γ < Real.pi / K)
    (b : Fin K) (r : Fin (sortedGammas K α).length) :
    activeAtLambda K α ((sortedLambdas K α)[(b : ℕ) * (sortedGammas K α).length + (r : ℕ)]'(by
      rw [sortedLambdas_length hK]; nlinarith [b.isLt, r.isLt])) =
      equivClassR K α (sortedGammas K α)[r] := by
  rw [activeAtLambda_block_eq hK α b r]
  simp [splitCount_eq_zero_of_lt K α h0, Nat.mod_eq_of_lt r.isLt]

theorem activeAtLambda_periodicity {N K : ℕ} (hK : 0 < K) (α : Fin N → ℝ)
    {l : ℕ} (hl : l + (sortedGammas K α).length < (sortedLambdas K α).length) :
    (sortedLambdas K α)[l + (sortedGammas K α).length] =
        (sortedLambdas K α)[l]'(by omega) + phaseStep K ∧
      activeAtLambda K α ((sortedLambdas K α)[l + (sortedGammas K α).length]) =
        activeAtLambda K α ((sortedLambdas K α)[l]'(by omega)) := by
  let D := (sortedGammas K α).length; have hL := sortedLambdas_length hK α
  have hD : 0 < D := Nat.pos_of_ne_zero fun h0 ↦ by
    dsimp only [D] at h0; rw [hL, h0, zero_mul] at hl; omega
  let b := l / D; let r := l % D; have hr : r < D := Nat.mod_lt l hD
  have hl_eq : b * D + r = l := by rw [mul_comm, Nat.div_add_mod]
  have hbs : b + 1 < K := (Nat.mul_lt_mul_left hD).mp (by nlinarith)
  have h1 := (getElem_congr_idx hl_eq.symm (by omega) _).trans
    (sortedLambdas_block_eq hK α ⟨b, Nat.lt_of_succ_lt hbs⟩ ⟨r, hr⟩)
  have h2 := (getElem_congr_idx (show (b + 1) * D + r = l + D by linarith).symm (by omega)
    _).trans (sortedLambdas_block_eq hK α ⟨b + 1, hbs⟩ ⟨r, hr⟩)
  have hstep : (sortedLambdas K α)[l + D] = (sortedLambdas K α)[l]'(by omega) + phaseStep K := by
    rw [h1, h2]; split_ifs <;> · push_cast; ring
  exact ⟨hstep, by rw [hstep]; exact activeAtLambda_add_phaseStep hK α _⟩

theorem activeAtLambda_periodicity_distinct {N K : ℕ} (hK : 0 < K) (α : Fin N → ℝ)
    (hdist : ∀ n₁ n₂ : Fin N, n₁ ≠ n₂ → reducedPhase K (α n₁) ≠ reducedPhase K (α n₂)) :
    (sortedGammas K α).length = N ∧ (sortedLambdas K α).length = N * K ∧
      ∀ (l : ℕ) (hl : l + N < N * K),
        activeAtLambda K α ((sortedLambdas K α)[l + N]'(by
            rw [sortedLambdas_length_distinct hK α hdist]; exact hl)) =
          activeAtLambda K α ((sortedLambdas K α)[l]'(by
            rw [sortedLambdas_length_distinct hK α hdist]; omega)) := by
  have hD := sortedGammas_length_distinct K α hdist
  have hL := sortedLambdas_length_distinct hK α hdist
  exact ⟨hD, hL, fun l hl ↦ by
    simpa [hD] using (activeAtLambda_periodicity hK α (by rw [hD, hL]; exact hl)).2⟩

/-! ### Cascaded Gain Shift and Periodicity of $|g_{c,l}|$ -/

lemma cascadedGain_add_const {N : ℕ} (h : Fin N → ℂ) (θ : Fin N → ℝ) (δ : ℝ) :
    cascadedGain h (fun n ↦ θ n + δ) = unitPhasor δ * cascadedGain h θ := by
  rw [cascadedGain_def, cascadedGain_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [unitPhasor_add]; ring

lemma norm_cascadedGain_add_const {N : ℕ} (h : Fin N → ℂ) (θ : Fin N → ℝ) (δ : ℝ) :
    ‖cascadedGain h (fun n ↦ θ n + δ)‖ = ‖cascadedGain h θ‖ := by
  rw [cascadedGain_add_const, norm_mul, norm_unitPhasor, one_mul]

/-- Left-continuous discrete phase configuration $\theta_n(\psi)$ associated with angle $\psi$. -/
def arcPhaseAt {N : ℕ} (K : ℕ) (hK : 0 < K) (α : Fin N → ℝ) (ψ : ℝ) (n : Fin N) : ℝ :=
  discretePhase K (leftPhaseIdx K hK (α n) ψ)
@[simp] theorem arcPhaseAt_apply {N : ℕ} (K : ℕ) (hK : 0 < K) (α : Fin N → ℝ) (ψ : ℝ)
    (n : Fin N) : arcPhaseAt K hK α ψ n = discretePhase K (leftPhaseIdx K hK (α n) ψ) := by
  unfold arcPhaseAt; rfl

private lemma leftStepIdx_bounds {K : ℕ} (hK : 0 < K) (α ϕ : ℝ) :
    boundaryAngle K α (leftStepIdx K α ϕ) < ϕ ∧
      ϕ ≤ boundaryAngle K α (leftStepIdx K α ϕ + 1) := by
  have hω := phaseStep_pos hK; let x := (ϕ - α) / phaseStep K
  have h1 : (((⌈x - 1 / 2⌉ : ℤ) : ℝ) - 1 / 2) * phaseStep K < ϕ - α := by
    rw [← lt_div_iff₀ hω]; dsimp only [x]; linarith [Int.ceil_lt_add_one (x - 1 / 2)]
  have h2 : ϕ - α ≤ (((⌈x - 1 / 2⌉ : ℤ) : ℝ) + 1 - 1 / 2) * phaseStep K := by
    rw [← div_le_iff₀ hω]; dsimp only [x]; linarith [Int.le_ceil (x - 1 / 2)]
  rw [leftStepIdx_def, boundaryAngle_def, boundaryAngle_def]; push_cast
  exact ⟨by linarith, by linarith⟩

lemma arcPhaseAt_const_on_Ico {N K : ℕ} (hK : 0 < K) (α : Fin N → ℝ) {μ₀ μ₁ : ℝ}
    (hle : μ₀ ≤ μ₁)
    (hno : ∀ n : Fin N, ∀ m : ℤ, boundaryAngle K (α n) m ∉ Set.Ico μ₀ μ₁) :
    arcPhaseAt K hK α μ₁ = arcPhaseAt K hK α μ₀ := by
  ext n; rw [arcPhaseAt_apply, arcPhaseAt_apply, leftPhaseIdx_def, leftPhaseIdx_def]
  have hb := leftStepIdx_bounds hK (α n) μ₀
  have hhi : μ₁ ≤ boundaryAngle K (α n) (leftStepIdx K (α n) μ₀ + 1) :=
    by_contra fun hgt ↦ hno n _ ⟨hb.2, not_le.mp hgt⟩
  simp [leftStepIdx_eq_of_mem_Ioc hK (α n) _ (lt_of_lt_of_le hb.1 hle) hhi]

theorem arcPhaseAt_step {N K : ℕ} (hK : 0 < K) (α : Fin N → ℝ) {μ₀ lam μ₁ : ℝ}
    (h0 : μ₀ < lam) (h1 : lam < μ₁)
    (honly : ∀ n : Fin N, ∀ m : ℤ, boundaryAngle K (α n) m ∈ Set.Icc μ₀ μ₁ →
      boundaryAngle K (α n) m = lam) :
    (∀ n ∈ activeAtLambda K α lam,
      leftStepIdx K (α n) μ₁ = leftStepIdx K (α n) μ₀ + 1 ∧
        (leftPhaseIdx K hK (α n) μ₁ : ℕ) = ((leftPhaseIdx K hK (α n) μ₀ : ℕ) + 1) % K ∧
        unitPhasor (arcPhaseAt K hK α μ₁ n) =
          unitPhasor (arcPhaseAt K hK α μ₀ n + phaseStep K)) ∧
      (∀ n ∉ activeAtLambda K α lam,
        leftStepIdx K (α n) μ₁ = leftStepIdx K (α n) μ₀ ∧
          leftPhaseIdx K hK (α n) μ₁ = leftPhaseIdx K hK (α n) μ₀ ∧
          arcPhaseAt K hK α μ₁ n = arcPhaseAt K hK α μ₀ n) := by
  have hω := phaseStep_pos hK
  have blt : ∀ α₀, StrictMono (boundaryAngle K α₀) := fun α₀ a b hab ↦ by
    rw [boundaryAngle_def, boundaryAngle_def]; nlinarith [(by exact_mod_cast hab : (a : ℝ) < b)]
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · obtain ⟨k, hk⟩ := (mem_activeAtLambda K α lam n).mp hn
    obtain ⟨r, hr⟩ := Circle.exp_eq_exp.mp (boundaryCircle_def K (α n) k ▸ hk)
    have hm₁ : boundaryAngle K (α n) ((k : ℤ) - r * K) = lam := by
      rw [boundaryAngle_def] at hr ⊢; rw [two_pi_eq_nat_mul_phaseStep hK] at hr
      push_cast at hr ⊢; linarith
    let m₀ := leftStepIdx K (α n) μ₀; have hb0 := leftStepIdx_bounds hK (α n) μ₀
    have hm_gt : m₀ < (k : ℤ) - r * K := (blt (α n)).lt_iff_lt.mp (by linarith)
    have hm_le : m₀ + 1 ≤ (k : ℤ) - r * K := by dsimp only [m₀] at hm_gt ⊢; omega
    have hlam_eq : boundaryAngle K (α n) (m₀ + 1) = lam := honly n (m₀ + 1)
      ⟨hb0.2, ((blt (α n)).monotone hm_le).trans (hm₁.le.trans h1.le)⟩
    have hhi : μ₁ ≤ boundaryAngle K (α n) (m₀ + 2) := by_contra fun hgt ↦ by
      have := blt (α n) (show m₀ + 1 < m₀ + 2 by omega)
      linarith [honly n (m₀ + 2) ⟨h0.le.trans (hlam_eq ▸ this.le), (not_le.mp hgt).le⟩]
    have hstep := leftStepIdx_eq_of_mem_Ioc hK (α n) (m₀ + 1) (hlam_eq ▸ h1)
      (by simpa [add_assoc] using hhi)
    refine ⟨hstep, ?_, ?_⟩
    · rw [leftPhaseIdx_def, leftPhaseIdx_def, hstep]
      exact_mod_cast show (((m₀ + 1).natMod K : ℕ) : ℤ) = ((m₀.natMod K + 1) % K : ℕ) by
        rw [int_natMod_cast hK, Int.natCast_emod, Nat.cast_add, Nat.cast_one, int_natMod_cast hK]
        simp [Int.add_emod]
    · rw [arcPhaseAt_apply, arcPhaseAt_apply, unitPhasor_leftPhaseIdx, hstep, unitPhasor_add,
        unitPhasor_leftPhaseIdx, ← unitPhasor_add]; congr 1; push_cast; ring
  · let m₀ := leftStepIdx K (α n) μ₀; have hb0 := leftStepIdx_bounds hK (α n) μ₀
    have hhi : μ₁ ≤ boundaryAngle K (α n) (m₀ + 1) := by_contra fun hgt ↦ hn <|
      (mem_activeAtLambda K α lam n).mpr ⟨⟨(m₀ + 1).natMod K, Int.natMod_lt hK.ne'⟩, by
        rw [boundaryCircle_natMod hK, boundaryCircle_def,
          honly n (m₀ + 1) ⟨hb0.2, (not_le.mp hgt).le⟩]⟩
    have hstep := leftStepIdx_eq_of_mem_Ioc hK (α n) m₀ (lt_trans hb0.1 (lt_trans h0 h1)) hhi
    exact ⟨hstep, by rw [leftPhaseIdx_def, leftPhaseIdx_def, hstep],
      by rw [arcPhaseAt_apply, arcPhaseAt_apply, leftPhaseIdx_def, leftPhaseIdx_def, hstep]⟩

lemma unitPhasor_arcPhaseAt_add_phaseStep {N K : ℕ} (hK : 0 < K) (α : Fin N → ℝ)
    (ψ : ℝ) (n : Fin N) :
    unitPhasor (arcPhaseAt K hK α (ψ + phaseStep K) n) =
      unitPhasor (arcPhaseAt K hK α ψ n + phaseStep K) := by
  rw [arcPhaseAt_apply, arcPhaseAt_apply, unitPhasor_leftPhaseIdx,
    leftStepIdx_add_phaseStep hK (α n) ψ, unitPhasor_add, unitPhasor_leftPhaseIdx,
    ← unitPhasor_add]; congr 1; push_cast; ring

lemma cascadedGain_arcPhaseAt_add_phaseStep {N K : ℕ} (hK : 0 < K) (h : Fin N → ℂ)
    (α : Fin N → ℝ) (ψ : ℝ) :
    cascadedGain h (arcPhaseAt K hK α (ψ + phaseStep K)) =
      unitPhasor (phaseStep K) * cascadedGain h (arcPhaseAt K hK α ψ) := by
  rw [show cascadedGain h (arcPhaseAt K hK α (ψ + phaseStep K)) =
      cascadedGain h (fun n ↦ arcPhaseAt K hK α ψ n + phaseStep K) by
    rw [cascadedGain_def, cascadedGain_def]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [unitPhasor_arcPhaseAt_add_phaseStep hK α ψ n],
    cascadedGain_add_const]

/-- Bi-infinite cyclic extension of sorted boundary angles $\lambda_m$ over $\mathbb{Z}$. -/
def cycLambda {N : ℕ} (K : ℕ) (α : Fin N → ℝ) (m : ℤ) : ℝ :=
  let L := (sortedLambdas K α).length
  if hL : 0 < L then (sortedLambdas K α)[m.natMod L]'(Int.natMod_lt hL.ne') +
    ((m / (L : ℤ) : ℤ) : ℝ) * (2 * Real.pi)
  else 0
private lemma cycLambda_idx {N : ℕ} (K : ℕ) (α : Fin N → ℝ)
    (hL : 0 < (sortedLambdas K α).length) (q : ℤ) {r : ℕ} (hr : r < (sortedLambdas K α).length) :
    cycLambda K α (q * (sortedLambdas K α).length + r) =
      (sortedLambdas K α)[r] + (q : ℝ) * (2 * Real.pi) := by
  let L := (sortedLambdas K α).length
  have hmod : (q * (L : ℤ) + r).natMod L = r := by
    rw [Int.natMod, Int.add_comm, mul_comm q (L : ℤ), Int.add_mul_emod_self_left,
      ← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt hr]
  have hdiv : (q * (L : ℤ) + r) / (L : ℤ) = q := by
    rw [Int.add_comm, Int.add_mul_ediv_right _ _ (Int.natCast_ne_zero.mpr hL.ne'),
      Int.ediv_eq_zero_of_lt (Int.natCast_nonneg r) (Int.ofNat_lt.mpr hr), zero_add]
  unfold cycLambda; dsimp only; simp only [hL, ↓reduceDIte]
  rw [getElem_congr_idx hmod _ hr, hdiv]
lemma cycLambda_nat {N : ℕ} (K : ℕ) (α : Fin N → ℝ) {l : ℕ}
    (hl : l < (sortedLambdas K α).length) : cycLambda K α (l : ℤ) = (sortedLambdas K α)[l] := by
  simpa using cycLambda_idx K α (by omega) 0 hl
lemma cycLambda_add_L {N : ℕ} (K : ℕ) (α : Fin N → ℝ) (m : ℤ)
    (hL : 0 < (sortedLambdas K α).length) :
    cycLambda K α (m + (sortedLambdas K α).length) = cycLambda K α m + 2 * Real.pi := by
  let L := (sortedLambdas K α).length; let r := m.natMod L
  have hr : r < L := Int.natMod_lt hL.ne'
  have hm : m = (m / (L : ℤ)) * (L : ℤ) + (r : ℤ) := by
    rw [int_natMod_cast hL m]; exact (Int.ediv_mul_add_emod m (L : ℤ)).symm
  have hadd : m + (L : ℤ) = (m / (L : ℤ) + 1) * (L : ℤ) + (r : ℤ) := by
    (conv_lhs => rw [hm]); ring
  rw [hadd, cycLambda_idx K α hL _ hr, show cycLambda K α m = cycLambda K α
    ((m / (L : ℤ)) * (L : ℤ) + (r : ℤ)) from congrArg _ hm, cycLambda_idx K α hL _ hr]
  push_cast; ring

lemma cycLambda_strictMono {N : ℕ} (K : ℕ) (α : Fin N → ℝ)
    (hL : 0 < (sortedLambdas K α).length) : StrictMono (cycLambda K α) := by
  let L := (sortedLambdas K α).length
  have hsucc : ∀ m : ℤ, cycLambda K α m < cycLambda K α (m + 1) := fun m ↦ by
    let q := m / (L : ℤ); let r := m.natMod L; have hr : r < L := Int.natMod_lt hL.ne'
    have hm : m = q * (L : ℤ) + (r : ℤ) := by
      rw [int_natMod_cast hL m]; exact (Int.ediv_mul_add_emod m (L : ℤ)).symm
    rw [hm, cycLambda_idx K α hL q hr]
    by_cases hlt : r + 1 < L
    · rw [show q * (L : ℤ) + (r : ℤ) + 1 = q * (L : ℤ) + ((r + 1 : ℕ) : ℤ) by push_cast; ring,
        cycLambda_idx K α hL q hlt]
      have hlt' := sortedLambdas_strictMono K α (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r) :
        (⟨r, hr⟩ : Fin L) < ⟨r + 1, hlt⟩)
      simp only [Fin.getElem_fin] at hlt'; linarith
    · have hrL : (r : ℤ) + 1 = L := by omega
      rw [show q * (L : ℤ) + (r : ℤ) + 1 = (q + 1) * (L : ℤ) + ((0 : ℕ) : ℤ) by
          rw [add_assoc, hrL]; push_cast; ring, cycLambda_idx K α hL (q + 1) hL]
      have h0 := (mem_boundaryAnglesSet_Ico K α ((mem_sortedLambdas K α).mp
        (List.getElem_mem hL))).1
      have h2 := (mem_boundaryAnglesSet_Ico K α ((mem_sortedLambdas K α).mp
        (List.getElem_mem hr))).2
      push_cast; linarith
  intro a b hab; obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_pos.mpr hab).le
  have hk_pos : 0 < k := by omega
  rw [show b = a + (k : ℤ) by omega]; clear hab hk
  induction k, hk_pos using Nat.le_induction with
  | base => exact hsucc a
  | succ m _ ih =>
    rw [show a + ((m + 1 : ℕ) : ℤ) = (a + (m : ℤ)) + 1 by push_cast; ring]
    exact lt_trans ih (hsucc _)

lemma cycLambda_add_period_D {N K : ℕ} (hK : 0 < K) (hN : 0 < N) (α : Fin N → ℝ) (m : ℤ) :
    cycLambda K α (m + (sortedGammas K α).length) = cycLambda K α m + phaseStep K := by
  let D := (sortedGammas K α).length; let L := (sortedLambdas K α).length
  have hLpos := sortedLambdas_length_pos hK hN α
  have hL_eq : L = D * K := sortedLambdas_length hK α
  let q := m / (L : ℤ); let l := m.natMod L; have hl : l < L := Int.natMod_lt hLpos.ne'
  have hm : m = q * (L : ℤ) + (l : ℤ) := by
    rw [int_natMod_cast hLpos m]; exact (Int.ediv_mul_add_emod m (L : ℤ)).symm
  rw [hm, cycLambda_idx K α hLpos q hl]
  by_cases hlt : l + D < L
  · rw [show q * (L : ℤ) + (l : ℤ) + (D : ℤ) = q * (L : ℤ) + ((l + D : ℕ) : ℤ) by
        push_cast; ring, cycLambda_idx K α hLpos q hlt, (activeAtLambda_periodicity hK α hlt).1]
    ring
  · have hK1 := Nat.sub_add_cancel hK
    have hmul : (K - 1) * D + D = L := by
      calc (K - 1) * D + D = (K - 1 + 1) * D := by ring
        _ = D * K := by rw [hK1, mul_comm]
        _ = L := hL_eq.symm
    have hlb : (K - 1) * D ≤ l := by omega
    let r := l - (K - 1) * D; have hr : r < D := by omega
    have hrL : r < L := lt_of_lt_of_le hr (by rw [hL_eq]; exact Nat.le_mul_of_pos_right D hK)
    have hlD : (l : ℤ) + D = L + r := by exact_mod_cast (by omega : l + D = L + r)
    rw [show q * (L : ℤ) + (l : ℤ) + (D : ℤ) = (q + 1) * (L : ℤ) + (r : ℤ) by linarith,
      cycLambda_idx K α hLpos (q + 1) hrL,
      (getElem_congr_idx (show 0 * D + r = r by simp).symm hrL _).trans
        (sortedLambdas_block_eq hK α ⟨0, hK⟩ ⟨r, hr⟩),
      (getElem_congr_idx (show (K - 1) * D + r = l by omega).symm hl _).trans
        (sortedLambdas_block_eq hK α ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ ⟨r, hr⟩),
      two_pi_eq_nat_mul_phaseStep hK]
    dsimp only; split_ifs <;> · rw [Nat.cast_sub (by omega : 1 ≤ K)]; push_cast; ring

/-- Canonical midpoint inside the $l$-th cyclic open arc $(\lambda_{l-1}, \lambda_l)$. -/
def arcSampleAngle {N : ℕ} (K : ℕ) (α : Fin N → ℝ) (l : ℤ) : ℝ :=
  (cycLambda K α (l - 1) + cycLambda K α l) / 2
theorem arcSampleAngle_def {N : ℕ} (K : ℕ) (α : Fin N → ℝ) (l : ℤ) :
    arcSampleAngle K α l = (cycLambda K α (l - 1) + cycLambda K α l) / 2 := by
  unfold arcSampleAngle; rfl
lemma arcSampleAngle_mem_Ioo {N : ℕ} (K : ℕ) (α : Fin N → ℝ)
    (hL : 0 < (sortedLambdas K α).length) (l : ℤ) :
    cycLambda K α (l - 1) < arcSampleAngle K α l ∧ arcSampleAngle K α l < cycLambda K α l :=
  let h := cycLambda_strictMono K α hL (show l - 1 < l by omega)
  arcSampleAngle_def K α l ▸ ⟨by linarith, by linarith⟩
lemma arcSampleAngle_add_period_D {N K : ℕ} (hK : 0 < K) (hN : 0 < N) (α : Fin N → ℝ) (l : ℤ) :
    arcSampleAngle K α (l + (sortedGammas K α).length) = arcSampleAngle K α l + phaseStep K := by
  simp only [arcSampleAngle_def]
  rw [show l + ((sortedGammas K α).length : ℤ) - 1 = (l - 1) + (sortedGammas K α).length by ring,
    cycLambda_add_period_D hK hN α (l - 1), cycLambda_add_period_D hK hN α l]; ring

lemma boundaryAngle_mem_range_cycLambda {N K : ℕ} (hK : 0 < K) (α : Fin N → ℝ)
    (n : Fin N) (m : ℤ) : ∃ idx : ℤ, cycLambda K α idx = boundaryAngle K (α n) m := by
  let L := (sortedLambdas K α).length; have hLpos : 0 < L := sortedLambdas_length_pos hK n.pos α
  let k : Fin K := ⟨m.natMod K, Int.natMod_lt hK.ne'⟩
  have hlam : realMod (2 * Real.pi) (boundaryAngle K (α n) (k : ℤ)) ∈ sortedLambdas K α := by
    rw [mem_sortedLambdas, boundaryAnglesSet_def, Finset.mem_image]
    exact ⟨(n, k), Finset.mem_univ _, rfl⟩
  obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hlam
  have hexp : Circle.exp (boundaryAngle K (α n) m) =
      Circle.exp (realMod (2 * Real.pi) (boundaryAngle K (α n) (k : ℤ))) := by
    rw [exp_realMod_two_pi, ← boundaryCircle_def, ← boundaryCircle_def,
      ← boundaryCircle_natMod hK (α n) m]
  obtain ⟨q, hq⟩ := Circle.exp_eq_exp.mp hexp
  exact ⟨q * (L : ℤ) + j, by rw [cycLambda_idx K α hLpos q hj, hj_eq, hq]⟩

lemma arcPhaseAt_eq_arcSampleAngle {N K : ℕ} (hK : 0 < K) (α : Fin N → ℝ) (l : ℤ)
    {ψ : ℝ} (h1 : cycLambda K α (l - 1) < ψ) (h2 : ψ ≤ cycLambda K α l) :
    arcPhaseAt K hK α ψ = arcPhaseAt K hK α (arcSampleAngle K α l) := by
  by_cases hN : N = 0
  · subst hN; ext n; exact Fin.elim0 n
  have hLpos := sortedLambdas_length_pos hK (Nat.pos_of_ne_zero hN) α
  have hs := arcSampleAngle_mem_Ioo K α hLpos l
  have hno : ∀ a b : ℝ, cycLambda K α (l - 1) < a → a ≤ b → b ≤ cycLambda K α l →
      ∀ n m, boundaryAngle K (α n) m ∉ Set.Ico a b := fun a b ha _ hb n m hmem ↦ by
    obtain ⟨idx, hidx⟩ := boundaryAngle_mem_range_cycLambda hK α n m; rw [← hidx] at hmem
    have := (cycLambda_strictMono K α hLpos).lt_iff_lt.mp (lt_of_lt_of_le ha hmem.1)
    have := (cycLambda_strictMono K α hLpos).lt_iff_lt.mp (lt_of_lt_of_le hmem.2 hb); omega
  rcases le_total ψ (arcSampleAngle K α l) with hle | hle
  · exact (arcPhaseAt_const_on_Ico hK α hle (hno ψ _ h1 hle hs.2.le)).symm
  · exact arcPhaseAt_const_on_Ico hK α hle (hno _ ψ hs.1 hle h2)

theorem cascadedGain_norm_period_D {N K : ℕ} (hK : 0 < K) (h : Fin N → ℂ) (α : Fin N → ℝ) :
    (∀ ψ : ℝ, ‖cascadedGain h (arcPhaseAt K hK α (ψ + phaseStep K))‖ =
        ‖cascadedGain h (arcPhaseAt K hK α ψ)‖) ∧
      (0 < N → ∀ l : ℤ,
        ‖cascadedGain h (arcPhaseAt K hK α
            (arcSampleAngle K α (l + (sortedGammas K α).length)))‖ =
          ‖cascadedGain h (arcPhaseAt K hK α (arcSampleAngle K α l))‖) :=
  ⟨fun ψ ↦ by
     rw [cascadedGain_arcPhaseAt_add_phaseStep hK h α ψ, norm_mul, norm_unitPhasor, one_mul],
   fun hN l ↦ by
     rw [arcSampleAngle_add_period_D hK hN α l,
       cascadedGain_arcPhaseAt_add_phaseStep hK h α _, norm_mul, norm_unitPhasor, one_mul]⟩

/-! ### Appendix: Elementwise Update Offset Ordering -/

/-- Elementwise update offset $\varphi(\alpha) = (\alpha - \phi_0 + \pi / K) \bmod \omega$. -/
def updateOffset (K : ℕ) (ϕ₀ α : ℝ) : ℝ := realMod (phaseStep K) (α - ϕ₀ + Real.pi / K)
theorem updateOffset_def (K : ℕ) (ϕ₀ α : ℝ) :
    updateOffset K ϕ₀ α = realMod (phaseStep K) (α - ϕ₀ + Real.pi / K) := by
  unfold updateOffset; rfl
lemma updateOffset_mem_Ico {K : ℕ} (hK : 0 < K) (ϕ₀ α : ℝ) :
    updateOffset K ϕ₀ α ∈ Set.Ico 0 (phaseStep K) :=
  updateOffset_def K ϕ₀ α ▸ realMod_mem_Ico (phaseStep_pos hK) _
lemma updateOffset_reducedPhase {K : ℕ} (hK : 0 < K) (ϕ₀ α : ℝ) :
    updateOffset K ϕ₀ (reducedPhase K α) = updateOffset K ϕ₀ α := by
  rw [updateOffset_def, updateOffset_def, realMod_eq_iff_exists_int (phaseStep_pos hK),
    reducedPhase_def, realMod_def]; exact ⟨-⌊α / phaseStep K⌋, by push_cast; ring⟩
lemma updateOffset_init_direct (K : ℕ) (α₀ α : ℝ) :
    updateOffset K (α₀ - Real.pi / K) α = realMod (phaseStep K) (α - α₀) := by
  by_cases hK : K = 0
  · subst hK; simp [updateOffset_def, phaseStep_def]
  · rw [updateOffset_def, show α - (α₀ - Real.pi / K) + Real.pi / K = (α - α₀) +
        (1 : ℤ) * phaseStep K by rw [phaseStep_def]; push_cast; ring,
      realMod_add_int_mul (phaseStep_pos (Nat.pos_of_ne_zero hK))]

/-- First boundary angle in $[\phi_0, \phi_0 + \omega)$ for reduced phase $\alpha$. -/
def firstBoundaryAfter (K : ℕ) (ϕ₀ α : ℝ) : ℝ := ϕ₀ + updateOffset K ϕ₀ α
theorem firstBoundaryAfter_def (K : ℕ) (ϕ₀ α : ℝ) :
    firstBoundaryAfter K ϕ₀ α = ϕ₀ + updateOffset K ϕ₀ α := by unfold firstBoundaryAfter; rfl
lemma firstBoundaryAfter_mem_Ico {K : ℕ} (hK : 0 < K) (ϕ₀ α : ℝ) :
    firstBoundaryAfter K ϕ₀ α ∈ Set.Ico ϕ₀ (ϕ₀ + phaseStep K) := by
  have h := updateOffset_mem_Ico hK ϕ₀ α
  rw [firstBoundaryAfter_def]; exact ⟨by linarith [h.1], by linarith [h.2]⟩
lemma exists_boundaryCircle_firstBoundaryAfter {K : ℕ} (hK : 0 < K) (ϕ₀ α : ℝ) :
    ∃ k : Fin K, Circle.exp (firstBoundaryAfter K ϕ₀ α) = boundaryCircle K α (k : ℤ) := by
  let m : ℤ := ⌊(α - ϕ₀ + Real.pi / K) / phaseStep K⌋
  refine ⟨⟨(1 - m).natMod K, Int.natMod_lt hK.ne'⟩, ?_⟩
  have hhalf : Real.pi / K = (1 / 2 : ℝ) * phaseStep K := by rw [phaseStep_def]; ring
  rw [show firstBoundaryAfter K ϕ₀ α = boundaryAngle K α (1 - m) by
    rw [firstBoundaryAfter_def, updateOffset_def, realMod_def, boundaryAngle_def]
    dsimp only [m]; push_cast; linarith [hhalf], ← boundaryCircle_def, ← boundaryCircle_natMod hK]
lemma firstBoundaryAfter_unique {K : ℕ} (hK : 0 < K) (ϕ₀ α lam : ℝ)
    (hmem : lam ∈ Set.Ico ϕ₀ (ϕ₀ + phaseStep K))
    (hk : ∃ k : Fin K, Circle.exp lam = boundaryCircle K α (k : ℤ)) :
    lam = firstBoundaryAfter K ϕ₀ α := by
  have hω := phaseStep_pos hK; obtain ⟨k, hk_eq⟩ := hk; rw [boundaryCircle_def] at hk_eq
  obtain ⟨r, hr⟩ := Circle.exp_eq_exp.mp hk_eq
  have hm1 : realMod (phaseStep K) (lam - ϕ₀) = lam - ϕ₀ :=
    realMod_eq_self (by linarith [hmem.1]) (by linarith [hmem.2])
  have hm2 : realMod (phaseStep K) (lam - ϕ₀) = updateOffset K ϕ₀ α := by
    rw [updateOffset_def, realMod_eq_iff_exists_int hω]; refine ⟨(k : ℤ) + r * (K : ℤ) - 1, ?_⟩
    rw [hr, boundaryAngle_def, two_pi_eq_nat_mul_phaseStep hK, phaseStep_def]; push_cast; ring
  rw [firstBoundaryAfter_def]; linarith

/-- Sorted ascending list of update offsets $\varphi(\gamma) \in [0, \omega)$. -/
def sortedUpdateOffsets {N : ℕ} (K : ℕ) (α : Fin N → ℝ) (ϕ₀ : ℝ) : List ℝ :=
  ((reducedClasses K α).image (updateOffset K ϕ₀)).sort (· ≤ ·)
theorem sortedUpdateOffsets_def {N : ℕ} (K : ℕ) (α : Fin N → ℝ) (ϕ₀ : ℝ) :
    sortedUpdateOffsets K α ϕ₀ =
      ((reducedClasses K α).image (updateOffset K ϕ₀)).sort (· ≤ ·) := by
  unfold sortedUpdateOffsets; rfl
lemma sortedUpdateOffsets_eq_image_univ {N K : ℕ} (hK : 0 < K) (α : Fin N → ℝ) (ϕ₀ : ℝ) :
    (reducedClasses K α).image (updateOffset K ϕ₀) =
      Finset.univ.image (fun n ↦ updateOffset K ϕ₀ (α n)) := by
  ext φ; simp only [Finset.mem_image, reducedClasses_def, Finset.mem_univ, true_and]; constructor
  · rintro ⟨γ, ⟨n, rfl⟩, rfl⟩; exact ⟨n, (updateOffset_reducedPhase hK ϕ₀ (α n)).symm⟩
  · rintro ⟨n, rfl⟩; exact ⟨reducedPhase K (α n), ⟨n, rfl⟩, updateOffset_reducedPhase hK ϕ₀ (α n)⟩
lemma updateOffset_injOn_reducedClasses {N K : ℕ} (hK : 0 < K) (α : Fin N → ℝ) (ϕ₀ : ℝ) :
    Set.InjOn (updateOffset K ϕ₀) (reducedClasses K α) := by
  have hω := phaseStep_pos hK; intro γ₁ h1 γ₂ h2 heq
  obtain ⟨m, hm⟩ := (realMod_eq_iff_exists_int hω _ _).mp (by simpa [updateOffset_def] using heq)
  have hred : reducedPhase K γ₁ = reducedPhase K γ₂ := by
    rw [reducedPhase_def, reducedPhase_def, realMod_eq_iff_exists_int hω]; exact ⟨m, by linarith⟩
  have hm₁ := mem_reducedClasses_Ico hK α h1; have hm₂ := mem_reducedClasses_Ico hK α h2
  rwa [reducedPhase_eq_self hm₁.1 hm₁.2, reducedPhase_eq_self hm₂.1 hm₂.2] at hred
lemma sortedUpdateOffsets_length {N K : ℕ} (hK : 0 < K) (α : Fin N → ℝ) (ϕ₀ : ℝ) :
    (sortedUpdateOffsets K α ϕ₀).length = (sortedGammas K α).length := by
  rw [sortedUpdateOffsets_def, sortedGammas_def, Finset.length_sort, Finset.length_sort]
  exact Finset.card_image_of_injOn (updateOffset_injOn_reducedClasses hK α ϕ₀)

lemma exists_cycLambda_window {N K : ℕ} (hK : 0 < K) (hN : 0 < N) (α : Fin N → ℝ) (ϕ₀ : ℝ) :
    ∃! i₀ : ℤ, cycLambda K α (i₀ - 1) < ϕ₀ ∧ ϕ₀ ≤ cycLambda K α i₀ := by
  classical
  let L := (sortedLambdas K α).length; have hLpos := sortedLambdas_length_pos hK hN α
  have hmono := cycLambda_strictMono K α hLpos
  obtain ⟨n_hi, hn_hi⟩ := exists_nat_gt ((ϕ₀ - cycLambda K α 0) / (2 * Real.pi))
  have h_hi : ϕ₀ ≤ cycLambda K α ((n_hi : ℤ) * (L : ℤ)) := by
    have hlt := (div_lt_iff₀ Real.two_pi_pos).mp hn_hi
    rw [show (n_hi : ℤ) * (L : ℤ) = (n_hi : ℤ) * (L : ℤ) + ((0 : ℕ) : ℤ) by ring,
      cycLambda_idx K α hLpos _ hLpos, ← cycLambda_nat K α hLpos]; push_cast; linarith
  obtain ⟨n_lo, hn_lo⟩ := exists_nat_gt ((cycLambda K α 0 - ϕ₀) / (2 * Real.pi))
  let m_lo : ℤ := -((n_lo : ℤ) * (L : ℤ))
  have h_lo : cycLambda K α m_lo < ϕ₀ := by
    have hlt := (div_lt_iff₀ Real.two_pi_pos).mp hn_lo
    rw [show m_lo = (-(n_lo : ℤ)) * (L : ℤ) + ((0 : ℕ) : ℤ) by dsimp only [m_lo]; ring,
      cycLambda_idx K α hLpos _ hLpos, ← cycLambda_nat K α hLpos]; push_cast; linarith
  have hm_le : m_lo ≤ (n_hi : ℤ) * (L : ℤ) :=
    (hmono.lt_iff_lt.mp (lt_of_lt_of_le h_lo h_hi)).le
  let S := (Finset.Icc m_lo ((n_hi : ℤ) * (L : ℤ))).filter (fun i ↦ ϕ₀ ≤ cycLambda K α i)
  have hSne : S.Nonempty := ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_le, le_rfl⟩, h_hi⟩⟩
  let i₀ := S.min' hSne
  have hi0_mem := Finset.mem_filter.mp (S.min'_mem hSne)
  have hi0_gt : m_lo < i₀ := hmono.lt_iff_lt.mp (lt_of_lt_of_le h_lo hi0_mem.2)
  have hprev : cycLambda K α (i₀ - 1) < ϕ₀ := by_contra fun hge ↦ by
    have hmem : i₀ - 1 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by have := (Finset.mem_Icc.mp hi0_mem.1).2; omega⟩,
       not_lt.mp hge⟩
    exact absurd (S.min'_le _ hmem) (by omega)
  refine ⟨i₀, ⟨hprev, hi0_mem.2⟩, fun j ⟨hj1, hj2⟩ ↦ by_contra fun hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hmono.monotone (show j ≤ i₀ - 1 by omega); linarith
  · have := hmono.monotone (show i₀ ≤ j - 1 by omega); linarith

theorem appendixb_order_eq {N K : ℕ} (hK : 0 < K) (hN : 0 < N) (α : Fin N → ℝ) (ϕ₀ : ℝ) :
    let D := (sortedGammas K α).length
    ((sortedUpdateOffsets K α ϕ₀).map (ϕ₀ + ·)).Pairwise (· < ·) ∧
      (∀ r : Fin D, ϕ₀ + (sortedUpdateOffsets K α ϕ₀)[r]'(by
          rw [sortedUpdateOffsets_length hK]; exact r.isLt) ∈ Set.Ico ϕ₀ (ϕ₀ + phaseStep K)) ∧
      (∀ (i₀ : ℤ), cycLambda K α (i₀ - 1) < ϕ₀ → ϕ₀ ≤ cycLambda K α i₀ →
        ∀ r : Fin D,
          cycLambda K α (i₀ + (r : ℤ)) =
            ϕ₀ + (sortedUpdateOffsets K α ϕ₀)[r]'(by
              rw [sortedUpdateOffsets_length hK]; exact r.isLt) ∧
          ∀ γ ∈ reducedClasses K α,
            (updateOffset K ϕ₀ γ =
                (sortedUpdateOffsets K α ϕ₀)[r]'(by
                  rw [sortedUpdateOffsets_length hK]; exact r.isLt) ↔
              activeAtLambda K α (cycLambda K α (i₀ + (r : ℤ))) = equivClassR K α γ)) := by
  classical
  have hlen := sortedUpdateOffsets_length hK α ϕ₀
  have hpair_map : ((sortedUpdateOffsets K α ϕ₀).map (ϕ₀ + ·)).Pairwise (· < ·) := by
    rw [List.pairwise_map, sortedUpdateOffsets_def]
    exact ((Finset.sortedLT_sort _).pairwise).imp fun h ↦ by linarith
  have hmem_Ico : ∀ r : Fin (sortedGammas K α).length,
      ϕ₀ + (sortedUpdateOffsets K α ϕ₀)[r]'(by rw [hlen]; exact r.isLt) ∈
        Set.Ico ϕ₀ (ϕ₀ + phaseStep K) := fun r ↦ by
    obtain ⟨γ, _, hγ⟩ := Finset.mem_image.mp (show
      (sortedUpdateOffsets K α ϕ₀)[r]'(by rw [hlen]; exact r.isLt) ∈
        (reducedClasses K α).image (updateOffset K ϕ₀) from
      by rw [← Finset.mem_sort (· ≤ ·), ← sortedUpdateOffsets_def]; exact List.getElem_mem _)
    rw [← hγ, ← firstBoundaryAfter_def]; exact firstBoundaryAfter_mem_Ico hK ϕ₀ γ
  refine ⟨hpair_map, hmem_Ico, fun i₀ _ hi_hi ↦ ?_⟩
  have hLpos := sortedLambdas_length_pos hK hN α; have hmono := cycLambda_strictMono K α hLpos
  let L₁ := List.ofFn (fun r : Fin (sortedGammas K α).length ↦ cycLambda K α (i₀ + (r : ℤ)))
  let L₂ := (sortedUpdateOffsets K α ϕ₀).map (ϕ₀ + ·)
  have hL1_pair : L₁.Pairwise (· < ·) := List.pairwise_ofFn.mpr fun r₁ r₂ hr ↦
    hmono (Int.add_lt_add_left (Int.ofNat_lt.mpr (Fin.mk_lt_mk.mp hr)) i₀)
  have hL_eq : L₁ = L₂ := pairwise_lt_eq_of_subset hL1_pair hpair_map (fun x hx ↦ by
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hx)
    have hlo : ϕ₀ ≤ cycLambda K α (i₀ + (r : ℤ)) := le_trans hi_hi (hmono.monotone (by omega))
    have hhi : cycLambda K α (i₀ + (r : ℤ)) < ϕ₀ + phaseStep K := by
      have : (r : ℤ) < (sortedGammas K α).length := by exact_mod_cast r.isLt
      linarith [cycLambda_add_period_D hK hN α (i₀ - 1),
        hmono.monotone (show i₀ + r ≤ i₀ - 1 + (sortedGammas K α).length by omega)]
    let q := (i₀ + (r : ℤ)) / ((sortedLambdas K α).length : ℤ)
    let idx := (i₀ + (r : ℤ)).natMod (sortedLambdas K α).length
    have hidx_lt : idx < (sortedLambdas K α).length := Int.natMod_lt hLpos.ne'
    have hir : i₀ + (r : ℤ) = q * ((sortedLambdas K α).length : ℤ) + (idx : ℤ) := by
      rw [int_natMod_cast hLpos]; exact (Int.ediv_mul_add_emod _ _).symm
    have hmem_lam := (mem_sortedLambdas K α).mp (List.getElem_mem hidx_lt)
    rw [boundaryAnglesSet_eq_image_reducedClasses hK α, Finset.mem_image] at hmem_lam
    obtain ⟨⟨γ, k⟩, hγk, hlam_eq⟩ := hmem_lam
    simp only [Finset.mem_product, Finset.mem_univ, and_true] at hγk
    have hexp : Circle.exp (cycLambda K α (i₀ + (r : ℤ))) = boundaryCircle K γ (k : ℤ) := by
      rw [hir, cycLambda_idx K α hLpos q hidx_lt, Circle.exp_add, Circle.exp_int_mul_two_pi,
        mul_one, ← hlam_eq, exp_realMod_two_pi, boundaryCircle_def]
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨updateOffset K ϕ₀ γ,
      (by rw [sortedUpdateOffsets_def, Finset.mem_sort]; exact Finset.mem_image_of_mem _ hγk),
      (firstBoundaryAfter_def K ϕ₀ γ).symm.trans
        (firstBoundaryAfter_unique hK ϕ₀ γ _ ⟨hlo, hhi⟩ ⟨k, hexp⟩).symm⟩)
    (by simp [L₁, L₂, hlen])
  intro r
  have hr_eq : cycLambda K α (i₀ + (r : ℤ)) =
      ϕ₀ + (sortedUpdateOffsets K α ϕ₀)[r]'(by rw [hlen]; exact r.isLt) := by
    have hget := congrArg (fun lst : List ℝ ↦ lst[r.1]?) hL_eq
    simpa [L₁, L₂, List.getElem?_eq_getElem (by rw [hlen]; exact r.isLt)] using hget
  refine ⟨hr_eq, fun γ hγ ↦ ⟨fun h_off ↦ ?_, fun hact ↦ ?_⟩⟩
  · obtain ⟨k, hk⟩ := exists_boundaryCircle_firstBoundaryAfter hK ϕ₀ γ
    rw [activeAtLambda_def, show cycLambda K α (i₀ + (r : ℤ)) = firstBoundaryAfter K ϕ₀ γ by
        rw [hr_eq, ← h_off, firstBoundaryAfter_def], hk]
    exact activeElements_boundaryCircle_int hK α hγ (k : ℤ)
  · obtain ⟨n, hn⟩ := equivClassR_nonempty_of_mem K α hγ
    obtain ⟨k, hk⟩ := (mem_activeAtLambda K α _ n).mp (hact ▸ hn)
    obtain ⟨j, hj⟩ := Set.mem_range.mp <|
      ((mem_equivClassR K α γ n).mp hn ▸ boundaryCircle_reducedPhase_eq hK (α n) ▸
        Set.mem_range_self k :
        boundaryCircle K (α n) (k : ℤ) ∈
          Set.range (fun j : Fin K ↦ boundaryCircle K γ (j : ℤ)))
    have huniq := firstBoundaryAfter_unique hK ϕ₀ γ _ (hr_eq ▸ hmem_Ico r)
      ⟨j, hk.symm.trans hj.symm⟩
    rw [hr_eq, firstBoundaryAfter_def] at huniq; linarith

end Papers.arxiv_2311_07686
