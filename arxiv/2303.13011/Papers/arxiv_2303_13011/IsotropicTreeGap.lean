module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jung-Chao Ban, Wen-Guei Hu, Guan-Yu Lai,
   "The entropy structures of axial products on $\mathbb{N}^d$ and Trees", arXiv:2303.13011
   (v1), https://arxiv.org/abs/2303.13011v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2303_13011.AxialEntropyStructure
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Isotropic Tree Entropy Gap and Transitive Infima (`arXiv:2303.13011v1`)

This module completes Section 2 (`banaxialextension.tex` lines 282--284, 372--400) of:
Jung-Chao Ban, Wen-Guei Hu, and Guan-Yu Lai,
*"The entropy structures of axial products on $\mathbb{N}^d$ and Trees"*, `arXiv:2303.13011v1`.

## Main results

* **Theorem 2.1, Part 4** (`isotropicTreeExtensionEntropySet_two_zero_dichotomy`,
  `closure_isotropicTreeExtensionEntropySet_two_zero_disjoint_Ioo`): every entropy value in
  $\mathcal{H}_i^{2,0}$ equals $0$ or is at least $\frac{\log 2}{2}$; consequently,
  $$\overline{\mathcal{H}_i^{2,0}} \cap \left(0, \frac{\log 2}{2}\right) = \emptyset.$$
* **Theorem 2.1 (combined)** (`theorem_2_1`): packages all four assertions of Theorem 2.1.
* **Theorem 2.2** (`isLatticeTransitive2D_isotropic_cycleBranch`,
  `hasLatticePeriodicPoint2D_isotropic_cycleBranch`, `isTreeTransitive2D_cycleBranch_one`,
  `hasTreePeriodicPoint2D_cycleBranch_one`, `theorem_2_2`): the infima of $\mathbf{H}^{2,0}$
  and $\mathcal{H}^{2,0}$ restricted to transitive axial products possessing a periodic point both
  equal $0$.
-/

public section

noncomputable section

open Filter Function Set SymbolicDynamics.FullShift
open scoped Topology BigOperators

namespace Papers.arxiv_2303_13011

/-! ### 1. Characterization of isotropic binary-tree Markov axial products -/

private theorem mem_isotropicTreeAxialProduct_markov_iff {k : ℕ}
    (M : Matrix (Fin k) (Fin k) ℕ) {t : FreeMonoid (Fin 2) → Fin k} :
    t ∈ isotropicTreeAxialProduct 2 (oneSidedMarkovShift M : Set (ℕ → Fin k)) ↔
      ∀ (g : FreeMonoid (Fin 2)) (c : Fin 2), M (t g) (t (g * FreeMonoid.of c)) = 1 := by
  rw [isotropicTreeAxialProduct_def, mem_treeAxialProduct_iff]
  constructor
  · intro ht g c
    have hray := ht g c
    rw [SetLike.mem_coe, mem_oneSidedMarkovShift_iff] at hray
    simpa [treeRay_apply] using hray 0
  · intro hstep g c
    rw [SetLike.mem_coe, mem_oneSidedMarkovShift_iff]
    intro n
    simp only [treeRay_apply, pow_succ]
    rw [← mul_assoc]
    exact hstep (g * (FreeMonoid.of c) ^ n) c

private theorem fullTreeAxialExtension_two_zero_eq_isotropic {k : ℕ}
    (M : Matrix (Fin k) (Fin k) ℕ) :
    fullTreeAxialExtension 2 0 (fun _ ↦ (oneSidedMarkovShift M : Set (ℕ → Fin k))) =
      isotropicTreeAxialProduct 2 (oneSidedMarkovShift M : Set (ℕ → Fin k)) := by
  rw [fullTreeAxialExtension_def, isotropicTreeAxialProduct_def]
  congr 1
  ext i
  rw [fullAxialFactors_of_le _ (Nat.zero_le _)]

/-! ### 2. Extendable and cyclic states; branching dichotomy on $\mathcal{H}_i^{2,0}$ -/

private def Extendable {k : ℕ} (M : Matrix (Fin k) (Fin k) ℕ) (a : Fin k) : Prop :=
  ∃ x ∈ oneSidedMarkovShift M, x 0 = a

private def OnCycle {k : ℕ} (M : Matrix (Fin k) (Fin k) ℕ) (a : Fin k) : Prop :=
  ∃ (L : ℕ) (_ : 1 ≤ L) (w : Fin (L + 1) → Fin k),
    (∀ j : Fin L, M (w j.castSucc) (w j.succ) = 1) ∧ w 0 = a ∧ w (Fin.last L) = a

private theorem extendable_of_mem_isotropic {k : ℕ} {M : Matrix (Fin k) (Fin k) ℕ}
    {t : FreeMonoid (Fin 2) → Fin k}
    (ht : t ∈ isotropicTreeAxialProduct 2 (oneSidedMarkovShift M : Set (ℕ → Fin k)))
    (g : FreeMonoid (Fin 2)) :
    Extendable M (t g) := by
  refine ⟨treeRay t g 0, ?_, by simp [treeRay_apply]⟩
  rw [isotropicTreeAxialProduct_def, mem_treeAxialProduct_iff] at ht
  exact ht g 0

private theorem extendable_of_onCycle {k : ℕ} {M : Matrix (Fin k) (Fin k) ℕ} {a : Fin k}
    (hc : OnCycle M a) :
    Extendable M a := by
  rcases hc with ⟨L, hL, w, hstep, hw0, hwL⟩
  have hLpos : 0 < L := by omega
  let x : ℕ → Fin k := fun n ↦ w ⟨n % L, Nat.lt_succ_of_lt (Nat.mod_lt n hLpos)⟩
  refine ⟨x, ?_, ?_⟩
  · rw [mem_oneSidedMarkovShift_iff]
    intro n
    dsimp [x]
    have hlt : n % L < L := Nat.mod_lt n hLpos
    have hs := hstep ⟨n % L, hlt⟩
    by_cases hwrap : n % L + 1 < L
    · have hmod' : (n + 1) % L = n % L + 1 := by
        have h1 : n + 1 = L * (n / L) + (n % L + 1) := by
          have := Nat.div_add_mod n L; omega
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hwrap]
      simpa [Fin.castSucc, Fin.succ, hmod'] using hs
    · have heq : n % L + 1 = L := by omega
      have hmod' : (n + 1) % L = 0 := by
        have h1 : n + 1 = L * (n / L + 1) := by
          have := Nat.div_add_mod n L; nlinarith
        rw [h1, Nat.mul_mod_right]
      have hlast : (⟨n % L, hlt⟩ : Fin L).succ = Fin.last L := by
        ext; simp [Fin.succ, Fin.last, heq]
      rw [hlast, hwL, ← hw0] at hs
      simpa [Fin.castSucc, hmod'] using hs
  · simp [x, hw0]

private theorem exists_next_onCycle {k : ℕ} {M : Matrix (Fin k) (Fin k) ℕ} {a : Fin k}
    (hc : OnCycle M a) :
    ∃ b : Fin k, M a b = 1 ∧ OnCycle M b := by
  rcases hc with ⟨L, hL, w, hstep, hw0, hwL⟩
  have hLpos : 0 < L := by omega
  let j0 : Fin L := ⟨0, hLpos⟩
  refine ⟨w j0.succ, ?_, ?_⟩
  · simpa [j0, hw0] using hstep j0
  · refine ⟨L, hL, fun r ↦ if hr : r.1 < L then
        w ⟨(r.1 + 1) % L, Nat.lt_succ_of_lt (Nat.mod_lt _ hLpos)⟩
      else w j0.succ, ?_, ?_, ?_⟩
    · intro r
      have hr_lt : r.1 < L := r.2
      simp only [Fin.val_castSucc, hr_lt, ↓reduceDIte]
      by_cases hlast : r.1 + 1 < L
      · simp only [Fin.val_succ, hlast, ↓reduceDIte]
        have hmod1 : (r.1 + 1) % L = r.1 + 1 := Nat.mod_eq_of_lt hlast
        by_cases h2 : r.1 + 2 < L
        · have hmod2 : (r.1 + 1 + 1) % L = r.1 + 2 := Nat.mod_eq_of_lt h2
          simpa [hmod1, hmod2, Fin.castSucc, Fin.succ] using hstep ⟨r.1 + 1, hlast⟩
        · have heq2 : r.1 + 1 + 1 = L := by omega
          have hmod2 : (r.1 + 1 + 1) % L = 0 := by rw [heq2, Nat.mod_self]
          have hs := hstep ⟨r.1 + 1, hlast⟩
          have hs_last : (⟨r.1 + 1, hlast⟩ : Fin L).succ = Fin.last L := by
            ext; simp [Fin.succ, Fin.last, heq2]
          rw [hs_last, hwL, ← hw0] at hs
          simpa [hmod1, hmod2, Fin.castSucc] using hs
      · have heq : r.1 + 1 = L := by omega
        have hmod1 : (r.1 + 1) % L = 0 := by rw [heq, Nat.mod_self]
        simp only [Fin.val_succ, hlast, ↓reduceDIte]
        simpa [hmod1, j0, Fin.castSucc] using hstep j0
    · simp only [Fin.val_zero, hLpos, ↓reduceDIte, zero_add]
      by_cases hL1 : L = 1
      · subst hL1
        have hlast : j0.succ = Fin.last 1 := by ext; rfl
        rw [hlast, hwL, ← hw0]
        simp
      · have h1lt : 1 < L := by omega
        apply congrArg w
        ext
        simp [j0, Nat.mod_eq_of_lt h1lt]
    · simp only [Fin.val_last, lt_irrefl, ↓reduceDIte]

/-- **Branching lower bound** (Theorem 2.1, Part 4, Case 3; `banaxialextension.tex` lines 376--380):
if $M$ has a cyclic state $a$ with two distinct extendable out-neighbors $b_0 \ne b_1$, then
$|\mathcal{P}(\Delta_n, X_M \times X_M)| \ge 2^{2^n}$ for all $n \ge 1$, and hence any entropy
limit $h$ of $X_M \times X_M$ satisfies $h \ge \frac{\log 2}{2}$. -/
private theorem log_two_div_two_le_of_branching_cycle {k : ℕ} {M : Matrix (Fin k) (Fin k) ℕ}
    {a b₀ b₁ : Fin k} (hcyc : OnCycle M a)
    (hb₀ : M a b₀ = 1) (hb₁ : M a b₁ = 1)
    (hext₀ : Extendable M b₀) (hext₁ : Extendable M b₁) (hne : b₀ ≠ b₁)
    {h : ℝ}
    (hent : HasTreeEntropy
      (isotropicTreeAxialProduct 2 (oneSidedMarkovShift M : Set (ℕ → Fin k))) h) :
    Real.log 2 / 2 ≤ h := by
  rcases hcyc with ⟨L, hL, w, hstep, hw0, hwL⟩
  rcases hext₀ with ⟨x₀, hx₀, hx₀0⟩
  rcases hext₁ with ⟨x₁, hx₁, hx₁0⟩
  have : NeZero L := ⟨by omega⟩
  let cyc : ZMod L → Fin k := fun q ↦ w ⟨q.val, Nat.lt_succ_of_lt (ZMod.val_lt q)⟩
  have hcyc_zero : cyc 0 = a := by simp [cyc, hw0]
  have hcyc_step : ∀ q : ZMod L, M (cyc q) (cyc (q + 1)) = 1 := by
    intro q
    have hq : q.val < L := ZMod.val_lt q
    have hs := hstep ⟨q.val, hq⟩
    by_cases hL1 : L = 1
    · subst hL1
      have hq0 : q = 0 := Subsingleton.elim q 0
      have hq1 : q + 1 = 0 := Subsingleton.elim (q + 1) 0
      have hlast : (⟨q.val, hq⟩ : Fin 1).succ = Fin.last 1 := by ext; simp [hq0]
      rw [hq1, hq0, hcyc_zero]
      rw [hlast, hwL] at hs
      simpa [hq0, hw0] using hs
    · have hval1 : (1 : ZMod L).val = 1 := ZMod.val_one'' hL1
      by_cases hwrap : q.val + 1 < L
      · have hval_add : (q + 1).val = q.val + 1 := by
          rw [ZMod.val_add, hval1, Nat.mod_eq_of_lt hwrap]
        simpa [cyc, hval_add, Fin.castSucc, Fin.succ] using hs
      · have heq : q.val + 1 = L := by omega
        have hval_add : (q + 1).val = 0 := by
          rw [ZMod.val_add, hval1, heq, Nat.mod_self]
        have hlast : (⟨q.val, hq⟩ : Fin L).succ = Fin.last L := by
          ext; simp [Fin.succ, Fin.last, heq]
        rw [hlast, hwL, ← hw0] at hs
        simpa [cyc, hval_add, Fin.castSucc] using hs
  let T := isotropicTreeAxialProduct 2 (oneSidedMarkovShift M : Set (ℕ → Fin k))
  have hcard_ge : ∀ n ≥ 1, 2 ^ (2 ^ n) ≤ projCard (treeBall 2 n) T := by
    intro n hn
    let build : (treeSphere 2 n → Bool) → FreeMonoid (Fin 2) → Fin k := fun σ g ↦
      if hlt : g.toList.length < n then
        cyc ((g.toList.length : ZMod L) - ((n - 1 : ℕ) : ZMod L))
      else
        let u : FreeMonoid (Fin 2) := FreeMonoid.ofList (g.toList.take n)
        have hu : u ∈ treeSphere 2 n := by
          rw [mem_treeSphere]
          simp [u, List.length_take, Nat.min_eq_left (not_lt.mp hlt)]
        if σ ⟨u, hu⟩ then x₁ (g.toList.length - n) else x₀ (g.toList.length - n)
    have hbuild_mem : ∀ σ : treeSphere 2 n → Bool, build σ ∈ T := by
      intro σ
      rw [mem_isotropicTreeAxialProduct_markov_iff]
      intro g c
      have hlen_mul : (g * FreeMonoid.of c).toList.length = g.toList.length + 1 := by
        simp [FreeMonoid.toList_mul]
      by_cases h1 : g.toList.length + 1 < n
      · have h0 : g.toList.length < n := by omega
        have h1' : (g * FreeMonoid.of c).toList.length < n := by omega
        dsimp only [build]
        rw [dite_eq_left h0, dite_eq_left h1', hlen_mul]
        push_cast
        have heq : ((g.toList.length : ZMod L) + 1) - ((n - 1 : ℕ) : ZMod L) =
            ((g.toList.length : ZMod L) - ((n - 1 : ℕ) : ZMod L)) + 1 := by ring
        rw [heq]
        exact hcyc_step _
      · by_cases h0 : g.toList.length < n
        · have heq_len : g.toList.length = n - 1 := by omega
          have h1' : ¬ (g * FreeMonoid.of c).toList.length < n := by omega
          have hsub0 : (g * FreeMonoid.of c).toList.length - n = 0 := by omega
          dsimp only [build]
          rw [dite_eq_left h0, dite_eq_right h1', heq_len, sub_self, hcyc_zero, hsub0]
          split_ifs
          · rw [hx₁0]; exact hb₁
          · rw [hx₀0]; exact hb₀
        · have h1' : ¬ (g * FreeMonoid.of c).toList.length < n := by omega
          have hge : n ≤ g.toList.length := not_lt.mp h0
          have htake : (g * FreeMonoid.of c).toList.take n = g.toList.take n := by
            rw [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.take_append_of_le_length hge]
          have hsub1 : (g * FreeMonoid.of c).toList.length - n = (g.toList.length - n) + 1 := by
            omega
          dsimp only [build]
          rw [dite_eq_right h0, dite_eq_right h1', hsub1]
          have hpre_eq :
              (⟨FreeMonoid.ofList ((g * FreeMonoid.of c).toList.take n), by
                rw [mem_treeSphere]; simp [List.length_take]; omega⟩ :
                treeSphere 2 n) =
              ⟨FreeMonoid.ofList (g.toList.take n), by
                rw [mem_treeSphere]; simp only [List.length_take, Nat.min_eq_left hge]⟩ :=
            Subtype.ext (congrArg FreeMonoid.ofList htake)
          rw [hpre_eq]
          split_ifs
          · exact (mem_oneSidedMarkovShift_iff.mp hx₁) (g.toList.length - n)
          · exact (mem_oneSidedMarkovShift_iff.mp hx₀) (g.toList.length - n)
    let f : (treeSphere 2 n → Bool) → admissibleBlocks T (treeBall 2 n) :=
      fun σ ↦ ⟨fun g ↦ build σ g.1, mem_admissibleBlocks_iff.mpr ⟨build σ, hbuild_mem σ, rfl⟩⟩
    have hf_inj : Function.Injective f := by
      intro σ₁ σ₂ hEq
      ext u
      have hu_len : u.1.toList.length = n := mem_treeSphere.mp u.2
      have hu_ball : u.1 ∈ treeBall 2 n := mem_treeBall.mpr (le_of_eq hu_len)
      have hval := congrArg (fun p : admissibleBlocks T (treeBall 2 n) ↦ p.1 ⟨u.1, hu_ball⟩) hEq
      have hnotlt : ¬ u.1.toList.length < n := by omega
      have htake_u : FreeMonoid.ofList (u.1.toList.take n) = u.1 := by
        apply FreeMonoid.ext
        simp [List.take_of_length_le (le_of_eq hu_len)]
      have hsub_u :
          (⟨FreeMonoid.ofList (u.1.toList.take n), by
            rw [mem_treeSphere]; simp [List.length_take, hu_len]⟩ : treeSphere 2 n) = u :=
        Subtype.ext htake_u
      dsimp only [f, build] at hval
      rw [dite_eq_right hnotlt, dite_eq_right hnotlt, hsub_u, hu_len, Nat.sub_self, hx₀0,
        hx₁0] at hval
      cases h1 : σ₁ u <;> cases h2 : σ₂ u <;> simp_all
    have hle := Nat.card_le_card_of_injective f hf_inj
    rw [projCard_def]
    calc
      2 ^ (2 ^ n) = Nat.card (treeSphere 2 n → Bool) := by
        rw [Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_bool,
          Nat.card_eq_fintype_card, Fintype.card_coe, card_treeSphere]
      _ ≤ Nat.card (admissibleBlocks T (treeBall 2 n)) := hle
  have hlim_lb : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ n * Real.log 2) / ((2 ^ (n + 1) - 1 : ℕ) : ℝ))
      atTop (𝓝 (Real.log 2 / 2)) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / 2) ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    have hden : Tendsto (fun n : ℕ ↦ 2 * (1 - ((1 : ℝ) / 2) ^ (n + 1))) atTop (𝓝 2) := by
      have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((1 : ℝ) / 2) ^ (n + 1)) atTop (𝓝 (1 - 0)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
      simpa using hsub.const_mul (2 : ℝ)
    have hquot : Tendsto (fun n : ℕ ↦ Real.log 2 / (2 * (1 - ((1 : ℝ) / 2) ^ (n + 1))))
        atTop (𝓝 (Real.log 2 / 2)) :=
      tendsto_const_nhds.div hden (by norm_num)
    refine hquot.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpow_ge : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
    rw [Nat.cast_sub hpow_ge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have h2n_ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
    have h2n1_ne : (2 : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) two_ne_zero
    have hden_ne : (2 : ℝ) ^ (n + 1) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ one_le_two (by omega)
      linarith
    have h2 : 2 * (1 - ((1 : ℝ) / 2) ^ (n + 1)) = ((2 : ℝ) ^ (n + 1) - 1) / (2 : ℝ) ^ n := by
      rw [div_pow, one_pow, pow_succ]
      field_simp [h2n_ne]
    rw [h2, div_div_eq_mul_div, mul_comm]
  rw [hasTreeEntropy_def] at hent
  refine le_of_tendsto_of_tendsto hlim_lb hent ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [treeEntropyRatio_def, card_treeBall_two]
  have hden_pos : (0 : ℝ) < ((2 ^ (n + 1) - 1 : ℕ) : ℝ) := by
    have : 1 ≤ 2 ^ (n + 1) - 1 := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 1 ≤ n + 1 by omega)
      omega
    exact Nat.cast_pos.mpr (by omega)
  refine div_le_div_of_nonneg_right ?_ hden_pos.le
  have hpos_pow : (0 : ℝ) < ((2 ^ (2 ^ n) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by positivity))
  have hlog := Real.log_le_log hpos_pow (Nat.cast_le.mpr (hcard_ge n hn))
  simpa [Nat.cast_pow, Real.log_pow] using hlog

/-- **Non-branching zero-entropy bound** (Theorem 2.1, Part 4, Case 2; `banaxialextension.tex`
lines 372--376): if no cyclic state of $M$ has two distinct extendable out-neighbors, then every
configuration in $X_M \times X_M$ is uniquely determined by its restriction to $\Delta_k$, so
$|\mathcal{P}(\Delta_n, X_M \times X_M)| \le |\mathcal{P}(\Delta_k, X_M \times X_M)|$ for all
$n \ge k$, and hence $h(X_M \times X_M) = 0$. -/
private theorem eq_zero_of_no_branching_cycle {k : ℕ} {M : Matrix (Fin k) (Fin k) ℕ}
    (huniq : ∀ a b₀ b₁ : Fin k, OnCycle M a →
      M a b₀ = 1 → M a b₁ = 1 → Extendable M b₀ → Extendable M b₁ → b₀ = b₁)
    (hne : (isotropicTreeAxialProduct 2 (oneSidedMarkovShift M : Set (ℕ → Fin k))).Nonempty)
    {h : ℝ}
    (hent : HasTreeEntropy
      (isotropicTreeAxialProduct 2 (oneSidedMarkovShift M : Set (ℕ → Fin k))) h) :
    h = 0 := by
  let T := isotropicTreeAxialProduct 2 (oneSidedMarkovShift M : Set (ℕ → Fin k))
  have hstep_uniq : ∀ a b : Fin k, OnCycle M a → M a b = 1 → Extendable M b → OnCycle M b := by
    intro a b ha hab hb
    rcases exists_next_onCycle ha with ⟨b', hab', hcb'⟩
    have heq : b = b' := huniq a b b' ha hab hab' hb (extendable_of_onCycle hcb')
    rwa [heq]
  have hdet : ∀ t₁ ∈ T, ∀ t₂ ∈ T,
      (∀ g ∈ treeBall 2 k, t₁ g = t₂ g) → ∀ g : FreeMonoid (Fin 2), t₁ g = t₂ g := by
    intro t₁ ht₁ t₂ ht₂ hagree g
    by_cases hlen : g.toList.length ≤ k
    · exact hagree g (mem_treeBall.mpr hlen)
    · have hklt : k < g.toList.length := not_le.mp hlen
      let pref : ℕ → FreeMonoid (Fin 2) := fun r ↦ FreeMonoid.ofList (g.toList.take r)
      have hpref_len : ∀ r ≤ g.toList.length, (pref r).toList.length = r := fun r hr ↦ by
        simp [pref, List.length_take, Nat.min_eq_left hr]
      have hpref_step : ∀ r, (hr : r < g.toList.length) →
          pref (r + 1) = pref r * FreeMonoid.of (g.toList[r]) := by
        intro r hr
        apply FreeMonoid.ext
        dsimp only [pref]
        rw [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.take_succ_eq_append_getElem hr]
      have hcard_lt : Fintype.card (Fin k) < Fintype.card (Fin (k + 1)) := by simp
      obtain ⟨i, j, hij, heq_ij⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun r : Fin (k + 1) ↦ t₁ (pref r.1)) hcard_lt
      have hlt_pair : ∃ i₀ j₀ : ℕ, i₀ < j₀ ∧ j₀ ≤ k ∧ t₁ (pref i₀) = t₁ (pref j₀) := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · exact ⟨i.1, j.1, hlt, Nat.le_of_lt_succ j.2, heq_ij⟩
        · exact ⟨j.1, i.1, hgt, Nat.le_of_lt_succ i.2, heq_ij.symm⟩
      rcases hlt_pair with ⟨i₀, j₀, hij₀, hj₀k, hloop⟩
      have hcyc_i₀ : OnCycle M (t₁ (pref i₀)) := by
        refine ⟨j₀ - i₀, by omega, fun r ↦ t₁ (pref (i₀ + r.1)), ?_, ?_, ?_⟩
        · intro r
          have hlt_r : i₀ + r.1 < g.toList.length := by omega
          have hnext : pref (i₀ + (r.1 + 1)) =
              pref (i₀ + r.1) * FreeMonoid.of (g.toList[i₀ + r.1]) := by
            simpa [Nat.add_assoc] using hpref_step (i₀ + r.1) hlt_r
          simpa [Fin.castSucc, Fin.succ, hnext] using
            (mem_isotropicTreeAxialProduct_markov_iff M).mp ht₁ (pref (i₀ + r.1))
              (g.toList[i₀ + r.1])
        · simp
        · have hadd : i₀ + (j₀ - i₀) = j₀ := by omega
          simp [Fin.last, hadd, hloop]
      have hind : ∀ d : ℕ, i₀ + d ≤ g.toList.length →
          OnCycle M (t₁ (pref (i₀ + d))) ∧ t₁ (pref (i₀ + d)) = t₂ (pref (i₀ + d)) := by
        intro d
        induction d with
        | zero =>
          intro _
          refine ⟨by simpa using hcyc_i₀, ?_⟩
          exact hagree (pref i₀) (mem_treeBall.mpr (by
            rw [hpref_len i₀ (by omega)]; omega))
        | succ d ih =>
          intro hd
          rcases ih (by omega) with ⟨hcyc_d, hEq_d⟩
          have hlt_d : i₀ + d < g.toList.length := by omega
          have hnext : pref (i₀ + (d + 1)) =
              pref (i₀ + d) * FreeMonoid.of (g.toList[i₀ + d]) := by
            simpa [Nat.add_assoc] using hpref_step (i₀ + d) hlt_d
          have hm1 : M (t₁ (pref (i₀ + d))) (t₁ (pref (i₀ + (d + 1)))) = 1 := by
            rw [hnext]
            exact (mem_isotropicTreeAxialProduct_markov_iff M).mp ht₁ _ _
          have hm2 : M (t₁ (pref (i₀ + d))) (t₂ (pref (i₀ + (d + 1)))) = 1 := by
            rw [hEq_d, hnext]
            exact (mem_isotropicTreeAxialProduct_markov_iff M).mp ht₂ _ _
          have he1 : Extendable M (t₁ (pref (i₀ + (d + 1)))) :=
            extendable_of_mem_isotropic ht₁ _
          have he2 : Extendable M (t₂ (pref (i₀ + (d + 1)))) :=
            extendable_of_mem_isotropic ht₂ _
          exact ⟨hstep_uniq _ _ hcyc_d hm1 he1, huniq _ _ _ hcyc_d hm1 hm2 he1 he2⟩
      have hfinal := (hind (g.toList.length - i₀) (by omega)).2
      have hadd_len : i₀ + (g.toList.length - i₀) = g.toList.length := by omega
      have hpref_full : pref g.toList.length = g := by
        apply FreeMonoid.ext; simp [pref]
      rwa [hadd_len, hpref_full] at hfinal
  have hcard_le : ∀ n ≥ k, projCard (treeBall 2 n) T ≤ projCard (treeBall 2 k) T := by
    intro n hnk
    let restrict : admissibleBlocks T (treeBall 2 n) → admissibleBlocks T (treeBall 2 k) :=
      fun p ↦ ⟨fun g ↦ p.1 ⟨g.1, mem_treeBall.mpr (le_trans (mem_treeBall.mp g.2) hnk)⟩, by
        rcases mem_admissibleBlocks_iff.mp p.2 with ⟨t, ht, hpt⟩
        refine mem_admissibleBlocks_iff.mpr ⟨t, ht, funext fun g ↦ ?_⟩
        exact congrFun hpt ⟨g.1, mem_treeBall.mpr (le_trans (mem_treeBall.mp g.2) hnk)⟩⟩
    have hres_inj : Function.Injective restrict := by
      intro p₁ p₂ hEq
      rcases mem_admissibleBlocks_iff.mp p₁.2 with ⟨t₁, ht₁, hp₁⟩
      rcases mem_admissibleBlocks_iff.mp p₂.2 with ⟨t₂, ht₂, hp₂⟩
      have hagree : ∀ g ∈ treeBall 2 k, t₁ g = t₂ g := by
        intro g hg
        have hval := congrArg (fun q : admissibleBlocks T (treeBall 2 k) ↦ q.1 ⟨g, hg⟩) hEq
        dsimp only [restrict] at hval
        rw [← hp₁, ← hp₂] at hval
        exact hval
      have hall := hdet t₁ ht₁ t₂ ht₂ hagree
      apply Subtype.ext
      funext g
      rw [← hp₁, ← hp₂]
      exact hall g.1
    rw [projCard_def, projCard_def]
    exact Nat.card_le_card_of_injective restrict hres_inj
  have hnonneg : 0 ≤ h := hasTreeEntropy_nonneg hne hent
  have hle_zero : h ≤ 0 := by
    let C : ℝ := Real.log (projCard (treeBall 2 k) T)
    have hlim_ub : Tendsto (fun n : ℕ ↦ C / ((treeBall 2 n).card : ℝ)) atTop (𝓝 0) := by
      have hcard_atTop : Tendsto (fun n : ℕ ↦ ((treeBall 2 n).card : ℝ)) atTop atTop := by
        have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
        refine tendsto_atTop_mono (fun n ↦ ?_) h2
        rw [card_treeBall_two]
        have hle_n : n ≤ 2 ^ (n + 1) - 1 := by
          have : n + 1 ≤ 2 ^ (n + 1) := Nat.le_of_lt Nat.lt_two_pow_self
          omega
        exact_mod_cast hle_n
      exact tendsto_const_nhds.div_atTop hcard_atTop
    rw [hasTreeEntropy_def] at hent
    refine le_of_tendsto_of_tendsto hent hlim_ub ?_
    filter_upwards [eventually_ge_atTop k] with n hnk
    rw [treeEntropyRatio_def]
    have hball_pos : (0 : ℝ) < ((treeBall 2 n).card : ℝ) := by
      rw [card_treeBall_two]
      have : 1 ≤ 2 ^ (n + 1) - 1 := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 1 ≤ n + 1 by omega)
        omega
      exact Nat.cast_pos.mpr (by omega)
    refine div_le_div_of_nonneg_right ?_ hball_pos.le
    rcases hne with ⟨t₀, ht₀⟩
    have hmem0 : (fun g : treeBall 2 n ↦ t₀ g.1) ∈ admissibleBlocks T (treeBall 2 n) :=
      mem_admissibleBlocks_iff.mpr ⟨t₀, ht₀, rfl⟩
    have hpos_card : 0 < projCard (treeBall 2 n) T := by
      rw [projCard_def]
      exact @Nat.card_pos _ ⟨⟨_, hmem0⟩⟩ _
    exact Real.log_le_log (Nat.cast_pos.mpr hpos_card) (Nat.cast_le.mpr (hcard_le n hnk))
  exact le_antisymm hle_zero hnonneg

/-- **Dichotomy for $\mathcal{H}_i^{2,0}$** (`banaxialextension.tex` lines 283, 372--380):
every topological entropy value $h \in \mathcal{H}_i^{2,0}$ of an isotropic binary-tree axial
product of SFTs satisfies either $h = 0$ or $h \ge \frac{\log 2}{2}$. -/
theorem isotropicTreeExtensionEntropySet_two_zero_dichotomy {h : ℝ}
    (hh : h ∈ isotropicTreeExtensionEntropySet 2 0) :
    h = 0 ∨ Real.log 2 / 2 ≤ h := by
  rw [isotropicTreeExtensionEntropySet_def] at hh
  rcases hh with ⟨k, _, M, _, hne, hent⟩
  rw [fullTreeAxialExtension_two_zero_eq_isotropic] at hne hent
  by_cases hbr : ∃ a b₀ b₁ : Fin k, OnCycle M a ∧
      M a b₀ = 1 ∧ M a b₁ = 1 ∧ Extendable M b₀ ∧ Extendable M b₁ ∧ b₀ ≠ b₁
  · rcases hbr with ⟨a, b₀, b₁, hcyc, hb₀, hb₁, he₀, he₁, hne_b⟩
    right
    exact log_two_div_two_le_of_branching_cycle hcyc hb₀ hb₁ he₀ he₁ hne_b hent
  · left
    push Not at hbr
    exact eq_zero_of_no_branching_cycle hbr hne hent

/-- **Theorem 2.1, Part 4** (`banaxialextension.tex` lines 283, 372--380):
the closure of $\mathcal{H}_i^{2,0}$ does not intersect the open interval
$\left(0, \frac{\log 2}{2}\right)$. -/
theorem closure_isotropicTreeExtensionEntropySet_two_zero_disjoint_Ioo :
    closure (isotropicTreeExtensionEntropySet 2 0) ∩ Set.Ioo (0 : ℝ) (Real.log 2 / 2) = ∅ := by
  have hsub : isotropicTreeExtensionEntropySet 2 0 ⊆ ({0} : Set ℝ) ∪ Set.Ici (Real.log 2 / 2) := by
    intro h hh
    rcases isotropicTreeExtensionEntropySet_two_zero_dichotomy hh with rfl | hge
    · left; rfl
    · right; exact hge
  have hclosed : IsClosed (({0} : Set ℝ) ∪ Set.Ici (Real.log 2 / 2)) :=
    isClosed_singleton.union isClosed_Ici
  have hcl : closure (isotropicTreeExtensionEntropySet 2 0) ⊆
      ({0} : Set ℝ) ∪ Set.Ici (Real.log 2 / 2) :=
    hclosed.closure_subset_iff.mpr hsub
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x ⟨hx_cl, hx_pos, hx_lt⟩
  rcases hcl hx_cl with rfl | hge
  · linarith
  · rw [Set.mem_Ici] at hge
    linarith

/-- **Theorem 2.1 (complete statement)** (`banaxialextension.tex` lines
282--284): the closures of $\mathbf{H}_i^{2,0}$, $\mathbf{H}^{2,0}$, and $\mathcal{H}^{2,0}$ equal
$[0, \infty)$, and the closure of $\mathcal{H}_i^{2,0}$ does not intersect
$(0, \frac{\log 2}{2})$. -/
theorem theorem_2_1 :
    closure (isotropicLatticeExtensionEntropySet 2 0) = Set.Ici (0 : ℝ) ∧
    closure (latticeExtensionEntropySet 2 0) = Set.Ici (0 : ℝ) ∧
    closure (treeExtensionEntropySet 2 0) = Set.Ici (0 : ℝ) ∧
    closure (isotropicTreeExtensionEntropySet 2 0) ∩ Set.Ioo (0 : ℝ) (Real.log 2 / 2) = ∅ :=
  ⟨closure_isotropicLatticeExtensionEntropySet_two_zero,
   closure_latticeExtensionEntropySet_two_zero,
   closure_treeExtensionEntropySet_two_zero,
   closure_isotropicTreeExtensionEntropySet_two_zero_disjoint_Ioo⟩

/-! ### 3. Section 2.2: Transitivity, periodic points, and Theorem 2.2 -/

/-- The isotropic lattice axial product $X_{m,n} \otimes X_{m,n}$ on $\mathbb{N}^2$ is transitive
(`banaxialextension.tex` lines 388--400). -/
theorem isLatticeTransitive2D_isotropic_cycleBranch (m n : ℕ) [NeZero n] :
    IsLatticeTransitive2D
      (isotropicLatticeAxialProduct 2
        (cycleBranchShift m n : Set (ℕ → Fin (2 ^ m + n - 1)))) := by
  classical
  rw [isLatticeTransitive2D_def]
  intro U u v hu hv
  rcases mem_admissibleBlocks_iff.mp hu with ⟨y₁, hy₁, rfl⟩
  rcases mem_admissibleBlocks_iff.mp hv with ⟨y₂, hy₂, rfl⟩
  have hph₁ := (mem_isotropicLatticeAxialProduct_cycleBranchShift_iff m n).mp hy₁
  have hph₂ := (mem_isotropicLatticeAxialProduct_cycleBranchShift_iff m n).mp hy₂
  let M : ℕ := U.sup (fun g ↦ g 0) + 1
  let δ : ℕ := (cycleBranchPhase m n (y₂ 0) - cycleBranchPhase m n (y₁ 0) - (M : ZMod n)).val
  let p₁ : ℕ := M
  let p₂ : ℕ := δ + n
  have hp₁ : 1 ≤ p₁ := by dsimp [p₁, M]; omega
  have hp₂ : 1 ≤ p₂ := by dsimp [p₂]; have := NeZero.pos n; omega
  have hphase_shift : ((p₁ + p₂ : ℕ) : ZMod n) =
      cycleBranchPhase m n (y₂ 0) - cycleBranchPhase m n (y₁ 0) := by
    dsimp [p₁, p₂, δ]
    push_cast
    rw [ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]
    ring
  let x : (Fin 2 → ℕ) → Fin (2 ^ m + n - 1) := fun g ↦
    if g ∈ U then y₁ g
    else if p₁ ≤ g 0 ∧ p₂ ≤ g 1 then y₂ ![g 0 - p₁, g 1 - p₂]
    else canonicalPhaseState m n (cycleBranchPhase m n (y₁ 0) + ((g 0 + g 1 : ℕ) : ZMod n))
  have hx_phase : ∀ g : Fin 2 → ℕ,
      cycleBranchPhase m n (x g) =
        cycleBranchPhase m n (y₁ 0) + ((g 0 + g 1 : ℕ) : ZMod n) := by
    intro g
    dsimp only [x]
    split_ifs with h1 h2
    · exact hph₁ g
    · rw [hph₂]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hsum : (g 0 - p₁) + (g 1 - p₂) + (p₁ + p₂) = g 0 + g 1 := by omega
      have hcast : ((g 0 - p₁ + (g 1 - p₂) : ℕ) : ZMod n) =
          ((g 0 + g 1 : ℕ) : ZMod n) - ((p₁ + p₂ : ℕ) : ZMod n) := by
        have h := congrArg (fun k : ℕ ↦ (k : ZMod n)) hsum
        rw [Nat.cast_add] at h
        rw [← h, add_sub_cancel_right]
      rw [hcast, hphase_shift]
      ring
    · exact cycleBranchPhase_canonicalPhaseState m n _
  have hx_mem : x ∈ isotropicLatticeAxialProduct 2
      (cycleBranchShift m n : Set (ℕ → Fin (2 ^ m + n - 1))) := by
    rw [mem_isotropicLatticeAxialProduct_cycleBranchShift_iff]
    intro g
    rw [hx_phase g, hx_phase 0]
    simp
  refine ⟨p₁, hp₁, p₂, hp₂, x, hx_mem, ?_, ?_⟩
  · funext g
    simp [x, g.2]
  · funext g
    have hnotU : ![p₁, p₂] + g.1 ∉ U := by
      intro hmem
      have hle : (![p₁, p₂] + g.1) 0 ≤ U.sup (fun h ↦ h 0) :=
        Finset.le_sup (f := fun h : Fin 2 → ℕ ↦ h 0) hmem
      simp only [Pi.add_apply, Matrix.cons_val_zero] at hle
      dsimp only [p₁, M] at hle
      omega
    have hge : p₁ ≤ (![p₁, p₂] + g.1) 0 ∧ p₂ ≤ (![p₁, p₂] + g.1) 1 := by
      simp
    simp only [shift_apply, x, hnotU, ↓reduceIte, hge, and_self]
    congr 1
    funext i
    fin_cases i <;> simp

/-- The isotropic lattice axial product $X_{m,n} \otimes X_{m,n}$ on $\mathbb{N}^2$ has a periodic
point (`banaxialextension.tex` lines 389, 399). -/
theorem hasLatticePeriodicPoint2D_isotropic_cycleBranch (m n : ℕ) [NeZero n] :
    HasLatticePeriodicPoint2D
      (isotropicLatticeAxialProduct 2
        (cycleBranchShift m n : Set (ℕ → Fin (2 ^ m + n - 1)))) := by
  have hn : 1 ≤ n := NeZero.pos n
  let x : (Fin 2 → ℕ) → Fin (2 ^ m + n - 1) :=
    fun g ↦ canonicalPhaseState m n ((g 0 + g 1 : ℕ) : ZMod n)
  rw [hasLatticePeriodicPoint2D_def]
  refine ⟨x, ?_, n, hn, n, hn, ?_⟩
  · rw [mem_isotropicLatticeAxialProduct_cycleBranchShift_iff]
    intro g
    simp [x]
  · funext g
    simp only [shift_apply, x, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    congr 1
    push_cast
    rw [ZMod.natCast_self]
    ring

/-- The binary-tree axial product $X_{m,n} \times X_I$ on $\mathcal{T}_2$ is transitive
(`banaxialextension.tex` lines 390--400). -/
theorem isTreeTransitive2D_cycleBranch_one (m n : ℕ) [NeZero n] :
    IsTreeTransitive2D
      (treeAxialProduct2D
        (cycleBranchShift m n : Set (ℕ → Fin (2 ^ m + n - 1)))
        (oneSidedMarkovShift (1 : Matrix (Fin (2 ^ m + n - 1)) (Fin (2 ^ m + n - 1)) ℕ) :
          Set (ℕ → Fin (2 ^ m + n - 1)))) := by
  classical
  rw [isTreeTransitive2D_def]
  intro U u v hu hv
  rcases mem_admissibleBlocks_iff.mp hu with ⟨y₁, hy₁, rfl⟩
  rcases mem_admissibleBlocks_iff.mp hv with ⟨y₂, hy₂, rfl⟩
  have hphase_of : ∀ y ∈ treeAxialProduct2D
        (cycleBranchShift m n : Set (ℕ → Fin (2 ^ m + n - 1)))
        (oneSidedMarkovShift (1 : Matrix (Fin (2 ^ m + n - 1)) (Fin (2 ^ m + n - 1)) ℕ) :
          Set (ℕ → Fin (2 ^ m + n - 1))),
      ∀ g : FreeMonoid (Fin 2),
        cycleBranchPhase m n (y g) =
          cycleBranchPhase m n (y 1) + (treeZeroCount g : ZMod n) := by
    intro y hy g
    rcases (mem_treeAxialProduct2D_cycleBranch_one_iff m n).mp hy with ⟨h0, h1⟩
    suffices ∀ l : List (Fin 2),
        cycleBranchPhase m n (y (FreeMonoid.ofList l)) =
          cycleBranchPhase m n (y 1) + (treeZeroCount (FreeMonoid.ofList l) : ZMod n) by
      simpa using this g.toList
    intro l
    induction l using List.reverseRecOn with
    | nil => simp [treeZeroCount_one]
    | append_singleton l c ih =>
      have hmul : FreeMonoid.ofList (l ++ [c]) = FreeMonoid.ofList l * FreeMonoid.of c := by
        apply FreeMonoid.ext; simp [FreeMonoid.toList_mul]
      rw [hmul]
      by_cases hc : c = 0
      · subst hc
        rw [h0 _, ih, treeZeroCount_mul_of_zero, Nat.cast_add, Nat.cast_one, add_assoc]
      · have hc1 : c = 1 := by
          ext; have := c.2; have hne : c.1 ≠ 0 := fun h ↦ hc (Fin.ext h); omega
        subst hc1
        rw [h1 _, ih, treeZeroCount_mul_of_one]
  have hph₁ := hphase_of y₁ hy₁
  have hph₂ := hphase_of y₂ hy₂
  have h1_y₁ := ((mem_treeAxialProduct2D_cycleBranch_one_iff m n).mp hy₁).2
  have h1_y₂ := ((mem_treeAxialProduct2D_cycleBranch_one_iff m n).mp hy₂).2
  let M : ℕ := U.sup (fun g ↦ g.toList.length) + 1
  let δ : ℕ := (cycleBranchPhase m n (y₂ 1) - cycleBranchPhase m n (y₁ 1) - (M : ZMod n)).val
  let r : ℕ := M + δ
  have hr_pos : 1 ≤ r := by dsimp [r, M]; omega
  have hr_gt : ∀ g ∈ U, g.toList.length < r := fun g hg ↦ by
    have hle : g.toList.length ≤ U.sup (fun h ↦ h.toList.length) :=
      Finset.le_sup (f := fun h : FreeMonoid (Fin 2) ↦ h.toList.length) hg
    dsimp [r, M]; omega
  have hphase_r : (r : ZMod n) =
      cycleBranchPhase m n (y₂ 1) - cycleBranchPhase m n (y₁ 1) := by
    dsimp [r, δ]
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  let w : FreeMonoid (Fin 2) := (FreeMonoid.of (0 : Fin 2)) ^ r
  have hw_list : w.toList = List.replicate r (0 : Fin 2) := by
    dsimp [w]
    induction r with
    | zero => rfl
    | succ s ih =>
      rw [pow_succ, FreeMonoid.toList_mul, FreeMonoid.toList_of, ih, List.replicate_succ']
  have hw_len : w.toList.length = r := by rw [hw_list, List.length_replicate]
  have hw_ne : w ≠ 1 := by
    intro h
    have := congrArg (fun z : FreeMonoid (Fin 2) ↦ z.toList.length) h
    rw [hw_len, FreeMonoid.toList_one, List.length_nil] at this
    omega
  have hw_zeros : treeZeroCount w = r := by
    rw [treeZeroCount_def, hw_list]
    induction r with
    | zero => rfl
    | succ s _ => simp [List.replicate_succ]
  let isPref : FreeMonoid (Fin 2) → Prop := fun g ↦ w.toList <+: g.toList
  let t : FreeMonoid (Fin 2) → Fin (2 ^ m + n - 1) := fun g ↦
    if isPref g then y₂ (FreeMonoid.ofList (g.toList.drop r)) else y₁ g
  have hdrop_mul : ∀ h : FreeMonoid (Fin 2),
      isPref (w * h) ∧ FreeMonoid.ofList ((w * h).toList.drop r) = h := by
    intro h
    refine ⟨⟨h.toList, by simp [FreeMonoid.toList_mul]⟩, ?_⟩
    apply FreeMonoid.ext
    rw [FreeMonoid.toList_ofList, FreeMonoid.toList_mul, List.drop_left' hw_len]
  have hpref_mul_one_iff : ∀ g : FreeMonoid (Fin 2),
      isPref (g * FreeMonoid.of 1) ↔ isPref g := by
    intro g
    constructor
    · rintro ⟨tail, htail⟩
      rw [FreeMonoid.toList_mul, FreeMonoid.toList_of] at htail
      rcases List.eq_nil_or_concat tail with rfl | ⟨tail', b, rfl⟩
      · rw [List.append_nil] at htail
        have hlast := congrArg List.getLast? htail
        rw [List.getLast?_append_of_ne_nil _ (by simp)] at hlast
        have hw_last : w.toList.getLast? = some (0 : Fin 2) := by
          rw [hw_list]
          have hr' : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
          rcases hr' with ⟨s, hs⟩
          rw [hs, List.replicate_succ', List.getLast?_append_of_ne_nil _ (by simp)]
          rfl
        rw [hw_last] at hlast
        simp at hlast
      · rw [List.concat_eq_append, ← List.append_assoc] at htail
        exact ⟨tail', List.append_inj_left' htail rfl⟩
    · rintro ⟨tail, htail⟩
      refine ⟨tail ++ [1], ?_⟩
      rw [FreeMonoid.toList_mul, FreeMonoid.toList_of, ← List.append_assoc, htail]
  have ht_phase : ∀ g : FreeMonoid (Fin 2),
      cycleBranchPhase m n (t g) =
        cycleBranchPhase m n (y₁ 1) + (treeZeroCount g : ZMod n) := by
    intro g
    dsimp only [t]
    split_ifs with hp
    · rcases hp with ⟨tail, htail⟩
      have hg_eq : g = w * FreeMonoid.ofList tail := by
        apply FreeMonoid.ext; simpa [FreeMonoid.toList_mul] using htail.symm
      have hdrop : FreeMonoid.ofList (g.toList.drop r) = FreeMonoid.ofList tail := by
        rw [hg_eq]; exact (hdrop_mul (FreeMonoid.ofList tail)).2
      rw [hdrop, hph₂]
      have hz : treeZeroCount g = r + treeZeroCount (FreeMonoid.ofList tail) := by
        rw [hg_eq, treeZeroCount_def, FreeMonoid.toList_mul, List.filter_append,
          List.length_append, ← treeZeroCount_def, ← treeZeroCount_def, hw_zeros]
      rw [hz, Nat.cast_add, hphase_r]
      ring
    · exact hph₁ g
  have ht_mem : t ∈ treeAxialProduct2D
      (cycleBranchShift m n : Set (ℕ → Fin (2 ^ m + n - 1)))
      (oneSidedMarkovShift (1 : Matrix (Fin (2 ^ m + n - 1)) (Fin (2 ^ m + n - 1)) ℕ) :
        Set (ℕ → Fin (2 ^ m + n - 1))) := by
    rw [mem_treeAxialProduct2D_cycleBranch_one_iff]
    refine ⟨fun g ↦ ?_, fun g ↦ ?_⟩
    · rw [ht_phase (g * FreeMonoid.of 0), ht_phase g, treeZeroCount_mul_of_zero,
        Nat.cast_add, Nat.cast_one, add_assoc]
    · dsimp only [t]
      by_cases hp : isPref g
      · have hp1 : isPref (g * FreeMonoid.of 1) := (hpref_mul_one_iff g).mpr hp
        simp only [hp, hp1, ↓reduceIte]
        have hlen_ge : r ≤ g.toList.length := by
          rcases hp with ⟨tail, htail⟩
          have hlen := congrArg List.length htail
          rw [List.length_append, hw_len] at hlen; omega
        have hdrop1 : FreeMonoid.ofList ((g * FreeMonoid.of 1).toList.drop r) =
            FreeMonoid.ofList (g.toList.drop r) * FreeMonoid.of 1 := by
          apply FreeMonoid.ext
          rw [FreeMonoid.toList_ofList, FreeMonoid.toList_mul, FreeMonoid.toList_mul,
            FreeMonoid.toList_ofList, FreeMonoid.toList_of, List.drop_append_of_le_length hlen_ge]
        rw [hdrop1]
        exact h1_y₂ _
      · have hp1 : ¬ isPref (g * FreeMonoid.of 1) := mt (hpref_mul_one_iff g).mp hp
        simp only [hp, hp1, ↓reduceIte]
        exact h1_y₁ g
  refine ⟨w, hw_ne, t, ht_mem, ?_, ?_⟩
  · ext g
    have hnot : ¬ isPref g.1 := by
      rintro ⟨tail, htail⟩
      have hlen := congrArg List.length htail
      rw [List.length_append, hw_len] at hlen
      have := hr_gt g.1 g.2
      omega
    simp [t, hnot]
  · funext g
    have hmul := hdrop_mul g.1
    simp only [mulShift_apply, t, hmul.1, ↓reduceIte, hmul.2]

/-- The binary-tree axial product $X_{m,n} \times X_I$ on $\mathcal{T}_2$ has a periodic point
(`banaxialextension.tex` lines 391, 399). -/
theorem hasTreePeriodicPoint2D_cycleBranch_one (m n : ℕ) [NeZero n] :
    HasTreePeriodicPoint2D
      (treeAxialProduct2D
        (cycleBranchShift m n : Set (ℕ → Fin (2 ^ m + n - 1)))
        (oneSidedMarkovShift (1 : Matrix (Fin (2 ^ m + n - 1)) (Fin (2 ^ m + n - 1)) ℕ) :
          Set (ℕ → Fin (2 ^ m + n - 1)))) := by
  let t : FreeMonoid (Fin 2) → Fin (2 ^ m + n - 1) :=
    fun g ↦ canonicalPhaseState m n (treeZeroCount g : ZMod n)
  rw [hasTreePeriodicPoint2D_def]
  refine ⟨t, ?_, FreeMonoid.of 1, ?_, ?_⟩
  · rw [mem_treeAxialProduct2D_cycleBranch_one_iff]
    refine ⟨fun g ↦ by simp [t, treeZeroCount_mul_of_zero], fun g ↦ by
      simp [t, treeZeroCount_mul_of_one]⟩
  · intro h
    have := congrArg (fun z : FreeMonoid (Fin 2) ↦ z.toList.length) h
    simp at this
  · ext g
    simp [mulShift_apply, t, treeZeroCount_of_one_mul]

/-- The set of entropies in $\mathbf{H}^{2,0}$ achieved by transitive $\mathbb{N}^2$ axial products
of SFTs possessing a periodic point (`banaxialextension.tex` lines 394--396). -/
@[nolint defsWithUnderscore]
def transitivePeriodicLatticeEntropySet : Set ℝ :=
  {h : ℝ | ∃ (k : ℕ) (_ : 0 < k) (M : Fin 2 → Matrix (Fin k) (Fin k) ℕ),
    (∀ i, (M i).IsZeroOne) ∧
    (fullLatticeAxialExtension 2 0
      (fun i ↦ (oneSidedMarkovShift (M i) : Set (ℕ → Fin k)))).Nonempty ∧
    IsLatticeTransitive2D (fullLatticeAxialExtension 2 0
      (fun i ↦ (oneSidedMarkovShift (M i) : Set (ℕ → Fin k)))) ∧
    HasLatticePeriodicPoint2D (fullLatticeAxialExtension 2 0
      (fun i ↦ (oneSidedMarkovShift (M i) : Set (ℕ → Fin k)))) ∧
    HasLatticeEntropy (fullLatticeAxialExtension 2 0
      (fun i ↦ (oneSidedMarkovShift (M i) : Set (ℕ → Fin k)))) h}

/-- Definitional expansion of `transitivePeriodicLatticeEntropySet`. -/
theorem transitivePeriodicLatticeEntropySet_def :
    transitivePeriodicLatticeEntropySet =
      {h : ℝ | ∃ (k : ℕ) (_ : 0 < k) (M : Fin 2 → Matrix (Fin k) (Fin k) ℕ),
        (∀ i, (M i).IsZeroOne) ∧
        (fullLatticeAxialExtension 2 0
          (fun i ↦ (oneSidedMarkovShift (M i) : Set (ℕ → Fin k)))).Nonempty ∧
        IsLatticeTransitive2D (fullLatticeAxialExtension 2 0
          (fun i ↦ (oneSidedMarkovShift (M i) : Set (ℕ → Fin k)))) ∧
        HasLatticePeriodicPoint2D (fullLatticeAxialExtension 2 0
          (fun i ↦ (oneSidedMarkovShift (M i) : Set (ℕ → Fin k)))) ∧
        HasLatticeEntropy (fullLatticeAxialExtension 2 0
          (fun i ↦ (oneSidedMarkovShift (M i) : Set (ℕ → Fin k)))) h} := by rfl

/-- The set of entropies in $\mathcal{H}^{2,0}$ achieved by transitive $\mathcal{T}_2$ axial
products of SFTs possessing a periodic point (`banaxialextension.tex` lines 394--396). -/
@[nolint defsWithUnderscore]
def transitivePeriodicTreeEntropySet : Set ℝ :=
  {h : ℝ | ∃ (k : ℕ) (_ : 0 < k) (M : Fin 2 → Matrix (Fin k) (Fin k) ℕ),
    (∀ i, (M i).IsZeroOne) ∧
    (fullTreeAxialExtension 2 0
      (fun i ↦ (oneSidedMarkovShift (M i) : Set (ℕ → Fin k)))).Nonempty ∧
    IsTreeTransitive2D (fullTreeAxialExtension 2 0
      (fun i ↦ (oneSidedMarkovShift (M i) : Set (ℕ → Fin k)))) ∧
    HasTreePeriodicPoint2D (fullTreeAxialExtension 2 0
      (fun i ↦ (oneSidedMarkovShift (M i) : Set (ℕ → Fin k)))) ∧
    HasTreeEntropy (fullTreeAxialExtension 2 0
      (fun i ↦ (oneSidedMarkovShift (M i) : Set (ℕ → Fin k)))) h}

/-- Definitional expansion of `transitivePeriodicTreeEntropySet`. -/
theorem transitivePeriodicTreeEntropySet_def :
    transitivePeriodicTreeEntropySet =
      {h : ℝ | ∃ (k : ℕ) (_ : 0 < k) (M : Fin 2 → Matrix (Fin k) (Fin k) ℕ),
        (∀ i, (M i).IsZeroOne) ∧
        (fullTreeAxialExtension 2 0
          (fun i ↦ (oneSidedMarkovShift (M i) : Set (ℕ → Fin k)))).Nonempty ∧
        IsTreeTransitive2D (fullTreeAxialExtension 2 0
          (fun i ↦ (oneSidedMarkovShift (M i) : Set (ℕ → Fin k)))) ∧
        HasTreePeriodicPoint2D (fullTreeAxialExtension 2 0
          (fun i ↦ (oneSidedMarkovShift (M i) : Set (ℕ → Fin k)))) ∧
        HasTreeEntropy (fullTreeAxialExtension 2 0
          (fun i ↦ (oneSidedMarkovShift (M i) : Set (ℕ → Fin k)))) h} := by rfl

/-- **Theorem 2.2, lattice part** (`banaxialextension.tex` lines 394--400):
$\inf \{h(X_1 \otimes X_2) \in \mathbf{H}^{2,0} : X_1 \otimes X_2 \text{ is transitive and has a
periodic point}\} = 0$. -/
theorem theorem_2_2_lattice : sInf transitivePeriodicLatticeEntropySet = 0 := by
  have hmem : ∀ n : ℕ, 1 ≤ n → Real.log 2 / (n : ℝ) ∈ transitivePeriodicLatticeEntropySet := by
    intro n hn
    have : NeZero n := ⟨by omega⟩
    rw [transitivePeriodicLatticeEntropySet_def]
    let M : Fin 2 → Matrix (Fin (2 ^ 1 + n - 1)) (Fin (2 ^ 1 + n - 1)) ℕ :=
      fun _ ↦ cycleBranchMatrix 1 n
    have hfull :
        fullLatticeAxialExtension 2 0
            (fun i ↦ (oneSidedMarkovShift (M i) : Set (ℕ → Fin (2 ^ 1 + n - 1)))) =
          isotropicLatticeAxialProduct 2
            (cycleBranchShift 1 n : Set (ℕ → Fin (2 ^ 1 + n - 1))) := by
      rw [fullLatticeAxialExtension_def, isotropicLatticeAxialProduct_def]
      congr 1; ext i; rw [fullAxialFactors_of_le _ (Nat.zero_le _)]
      simp [M, cycleBranchShift_def]
    refine ⟨2 ^ 1 + n - 1, by omega, M, fun _ ↦ isZeroOne_cycleBranchMatrix 1 n, ?_⟩
    rw [hfull]
    have hper := hasLatticePeriodicPoint2D_isotropic_cycleBranch 1 n
    have hne : (isotropicLatticeAxialProduct 2
        (cycleBranchShift 1 n : Set (ℕ → Fin (2 ^ 1 + n - 1)))).Nonempty := by
      rw [hasLatticePeriodicPoint2D_def] at hper
      rcases hper with ⟨x, hx, _⟩; exact ⟨x, hx⟩
    refine ⟨hne, isLatticeTransitive2D_isotropic_cycleBranch 1 n, hper, ?_⟩
    simpa using hasLatticeEntropy_isotropic_cycleBranch 1 n
  have hbdd : BddBelow transitivePeriodicLatticeEntropySet := by
    refine ⟨0, fun h hh ↦ ?_⟩
    rw [transitivePeriodicLatticeEntropySet_def] at hh
    rcases hh with ⟨k, _, M, _, hne, _, _, hent⟩
    exact hasLatticeEntropy_nonneg hne hent
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.log 2 / ε)
    have hN1 : 1 ≤ N + 1 := by omega
    have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hlt : Real.log 2 / ((N + 1 : ℕ) : ℝ) < ε := by
      rw [div_lt_iff₀ hNpos]
      have h1 : Real.log 2 < ε * (N : ℝ) := by
        rwa [div_lt_iff₀ hε, mul_comm] at hN
      have h2 : (N : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self N
      nlinarith
    have hle := csInf_le hbdd (hmem (N + 1) hN1)
    linarith
  · refine le_csInf ⟨_, hmem 1 le_rfl⟩ fun h hh ↦ ?_
    rw [transitivePeriodicLatticeEntropySet_def] at hh
    rcases hh with ⟨k, _, M, _, hne, _, _, hent⟩
    exact hasLatticeEntropy_nonneg hne hent

/-- **Theorem 2.2, binary-tree part** (`banaxialextension.tex` lines 394--400):
$\inf \{h(X_1 \times X_2) \in \mathcal{H}^{2,0} : X_1 \times X_2 \text{ is transitive and has a
periodic point}\} = 0$. -/
theorem theorem_2_2_tree : sInf transitivePeriodicTreeEntropySet = 0 := by
  have hmem : ∀ n : ℕ, 1 ≤ n → Real.log 2 / (2 * (n : ℝ)) ∈ transitivePeriodicTreeEntropySet := by
    intro n hn
    have : NeZero n := ⟨by omega⟩
    rw [transitivePeriodicTreeEntropySet_def]
    let M : Fin 2 → Matrix (Fin (2 ^ 1 + n - 1)) (Fin (2 ^ 1 + n - 1)) ℕ :=
      ![cycleBranchMatrix 1 n, 1]
    have hfull :
        fullTreeAxialExtension 2 0
            (fun i ↦ (oneSidedMarkovShift (M i) : Set (ℕ → Fin (2 ^ 1 + n - 1)))) =
          treeAxialProduct2D
            (cycleBranchShift 1 n : Set (ℕ → Fin (2 ^ 1 + n - 1)))
            (oneSidedMarkovShift (1 : Matrix (Fin (2 ^ 1 + n - 1)) (Fin (2 ^ 1 + n - 1)) ℕ) :
              Set (ℕ → Fin (2 ^ 1 + n - 1))) := by
      rw [fullTreeAxialExtension_def, treeAxialProduct2D_def]
      congr 1; ext i; rw [fullAxialFactors_of_le _ (Nat.zero_le _)]
      fin_cases i <;> simp [M, cycleBranchShift_def]
    refine ⟨2 ^ 1 + n - 1, by omega, M, fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact isZeroOne_cycleBranchMatrix 1 n
      · exact Matrix.IsZeroOne.one
    · rw [hfull]
      have hper := hasTreePeriodicPoint2D_cycleBranch_one 1 n
      have hne : (treeAxialProduct2D
          (cycleBranchShift 1 n : Set (ℕ → Fin (2 ^ 1 + n - 1)))
          (oneSidedMarkovShift (1 : Matrix (Fin (2 ^ 1 + n - 1)) (Fin (2 ^ 1 + n - 1)) ℕ) :
            Set (ℕ → Fin (2 ^ 1 + n - 1)))).Nonempty := by
        rw [hasTreePeriodicPoint2D_def] at hper
        rcases hper with ⟨t, ht, _⟩; exact ⟨t, ht⟩
      refine ⟨hne, isTreeTransitive2D_cycleBranch_one 1 n, hper, ?_⟩
      simpa using hasTreeEntropy_cycleBranch_one 1 n
  have hbdd : BddBelow transitivePeriodicTreeEntropySet := by
    refine ⟨0, fun h hh ↦ ?_⟩
    rw [transitivePeriodicTreeEntropySet_def] at hh
    rcases hh with ⟨k, _, M, _, hne, _, _, hent⟩
    exact hasTreeEntropy_nonneg hne hent
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.log 2 / (2 * ε))
    have hN1 : 1 ≤ N + 1 := by omega
    have h2Npos : (0 : ℝ) < 2 * ((N + 1 : ℕ) : ℝ) := by positivity
    have hlt : Real.log 2 / (2 * ((N + 1 : ℕ) : ℝ)) < ε := by
      rw [div_lt_iff₀ h2Npos]
      have h1 : Real.log 2 < (2 * ε) * (N : ℝ) := by
        rwa [div_lt_iff₀ (by positivity), mul_comm] at hN
      have h2 : (N : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self N
      nlinarith
    have hle := csInf_le hbdd (hmem (N + 1) hN1)
    linarith
  · refine le_csInf ⟨_, hmem 1 le_rfl⟩ fun h hh ↦ ?_
    rw [transitivePeriodicTreeEntropySet_def] at hh
    rcases hh with ⟨k, _, M, _, hne, _, _, hent⟩
    exact hasTreeEntropy_nonneg hne hent

/-- **Theorem 2.2 (combined)** (`banaxialextension.tex` lines 394--400):
both $\inf \mathbf{H}^{2,0}$ and $\inf \mathcal{H}^{2,0}$, taken over transitive axial products
having a periodic point, equal $0$. -/
theorem theorem_2_2 :
    sInf transitivePeriodicLatticeEntropySet = 0 ∧
    sInf transitivePeriodicTreeEntropySet = 0 :=
  ⟨theorem_2_2_lattice, theorem_2_2_tree⟩

end Papers.arxiv_2303_13011

end
