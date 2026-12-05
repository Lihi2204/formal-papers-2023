module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dukhovny, "Maximum Relative
   Divergence Principle for Grading Functions on Direct Products of Chains", arXiv:2303.14261,
   https://arxiv.org/abs/2303.14261. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_14261.ChainBundle

/-!
# Additively Separable Grading Functions on Products of Chain Bundles

Formalizes Section 5 of Alexander Dukhovny,
*Maximum Relative Divergence Principle for Grading Functions on Direct Products of Chains*
(`arXiv:2303.14261`).

## Main declarations

- `Papers.arxiv_2303_14261.pairBundle`, `leftProj`, `rightProj`, and `bundleProdOrderIso`:
  canonical decomposition of a product bundle `W = U \times V` (`ChainBundle (Fin.append n m)`).
- `Papers.arxiv_2303_14261.IsAdditivelySeparable` and `bundleRelDiv_addSeparable`
  (Proposition 1): additive decomposition
  `\mathcal{D}(F \Vert G)\vert_{U \times V} =
  \mathcal{D}(F_U \Vert G_U)\vert_U + \mathcal{D}(F_V \Vert G_V)\vert_V`.
- `Papers.arxiv_2303_14261.IsCompletelyAdditivelySeparable`,
  `bundleRelDiv_completelyAddSeparable`, and `bundleRelDiv_completelyAddSeparable_natural`
  (Corollary 1): decomposition across
  `R` component chains
  `\mathcal{D}(F \Vert G)\vert_W = \sum_{r=1}^R \mathcal{D}(F_r \Vert G_r)\vert_{X_r}`
  and decoupled component-wise maximization (`main.tex` line 399).
- `Papers.arxiv_2303_14261.bundleRelDiv_affineHeightAdjusted`: affine height-adjusted
  separable model `F(\vec{w}) = \sum_{r=1}^R F_r(w_r) + (a + b N(\vec{w}))` (`main.tex` lines
  401–407).

## Source correspondence

- `\label{+ separable GFs}` and `\label{add separable}`: `pairBundle`, `leftProj`, `rightProj`,
  `bundleProdOrderIso`, `IsAdditivelySeparable`, `naturalGF_pairBundle`.
- Proposition 1: `spliceMaximalChains`, `projLeftMaximalChain`,
  `projRightMaximalChain`, `relDivAlong_addSeparable`, `bundleRelDiv_addSeparable`.
- Corollary 1:
  `IsCompletelyAdditivelySeparable`, `bundleRelDiv_completelyAddSeparable`,
  `bundleRelDiv_completelyAddSeparable_natural`, `completelyAddSeparable_decoupled_mrdp`.
- Affine height-adjusted separable model (`main.tex` lines 401–407):
  `bundleRelDiv_affineHeightAdjusted`.

## Formalization Notes

- In Corollary 1 (`main.tex` line 394), the subscript on the right-hand side is printed as
  `\vert_{W_R}` instead of `\vert_{W_r}` (or `\vert_{X_r}`).
-/

@[expose] public section

namespace Papers.arxiv_2303_14261

open scoped BigOperators

/-! ### Product Decomposition `W = U × V` (`main.tex` lines 325–345) -/

/-- Pair two chain-bundle elements `u : ChainBundle n` and `v : ChainBundle m` into
`ChainBundle (Fin.append n m)`. -/
def pairBundle {R Q : ℕ} {n : Fin R → ℕ} {m : Fin Q → ℕ}
    (u : ChainBundle n) (v : ChainBundle m) : ChainBundle (Fin.append n m) :=
  Fin.addCases (motive := fun i ↦ Fin (Fin.append n m i + 1))
    (fun r ↦ Fin.cast (by simp) (u r))
    (fun q ↦ Fin.cast (by simp) (v q))

/-- Left projection from `ChainBundle (Fin.append n m)` onto `ChainBundle n`. -/
def leftProj {R Q : ℕ} {n : Fin R → ℕ} {m : Fin Q → ℕ}
    (w : ChainBundle (Fin.append n m)) : ChainBundle n :=
  fun r ↦ Fin.cast (by simp) (w (Fin.castAdd Q r))

/-- Right projection from `ChainBundle (Fin.append n m)` onto `ChainBundle m`. -/
def rightProj {R Q : ℕ} {n : Fin R → ℕ} {m : Fin Q → ℕ}
    (w : ChainBundle (Fin.append n m)) : ChainBundle m :=
  fun q ↦ Fin.cast (by simp) (w (Fin.natAdd R q))

@[simp]
theorem leftProj_apply {R Q : ℕ} {n : Fin R → ℕ} {m : Fin Q → ℕ}
    (w : ChainBundle (Fin.append n m)) (r : Fin R) :
    leftProj w r = Fin.cast (by simp) (w (Fin.castAdd Q r)) :=
  rfl

@[simp]
theorem rightProj_apply {R Q : ℕ} {n : Fin R → ℕ} {m : Fin Q → ℕ}
    (w : ChainBundle (Fin.append n m)) (q : Fin Q) :
    rightProj w q = Fin.cast (by simp) (w (Fin.natAdd R q)) :=
  rfl

@[simp]
theorem pairBundle_castAdd {R Q : ℕ} {n : Fin R → ℕ} {m : Fin Q → ℕ}
    (u : ChainBundle n) (v : ChainBundle m) (r : Fin R) :
    (pairBundle u v (Fin.castAdd Q r) : ℕ) = (u r : ℕ) := by
  simp [pairBundle]

@[simp]
theorem pairBundle_natAdd {R Q : ℕ} {n : Fin R → ℕ} {m : Fin Q → ℕ}
    (u : ChainBundle n) (v : ChainBundle m) (q : Fin Q) :
    (pairBundle u v (Fin.natAdd R q) : ℕ) = (v q : ℕ) := by
  simp [pairBundle]

@[simp]
theorem leftProj_pairBundle {R Q : ℕ} {n : Fin R → ℕ} {m : Fin Q → ℕ}
    (u : ChainBundle n) (v : ChainBundle m) :
    leftProj (pairBundle u v) = u := by
  ext r
  simp [leftProj, pairBundle]

@[simp]
theorem rightProj_pairBundle {R Q : ℕ} {n : Fin R → ℕ} {m : Fin Q → ℕ}
    (u : ChainBundle n) (v : ChainBundle m) :
    rightProj (pairBundle u v) = v := by
  ext q
  simp [rightProj, pairBundle]

@[simp]
theorem pairBundle_leftProj_rightProj {R Q : ℕ} {n : Fin R → ℕ} {m : Fin Q → ℕ}
    (w : ChainBundle (Fin.append n m)) :
    pairBundle (leftProj w) (rightProj w) = w := by
  ext idx
  cases idx using Fin.addCases with
  | left r => simp [pairBundle, leftProj]
  | right q => simp [pairBundle, rightProj]

@[simp]
theorem pairBundle_bot_bot {R Q : ℕ} (n : Fin R → ℕ) (m : Fin Q → ℕ) :
    pairBundle (⊥ : ChainBundle n) (⊥ : ChainBundle m) = (⊥ : ChainBundle (Fin.append n m)) := by
  ext idx
  cases idx using Fin.addCases with
  | left r =>
    rw [pairBundle_castAdd]
    rfl
  | right q =>
    rw [pairBundle_natAdd]
    rfl

@[simp]
theorem pairBundle_top_top {R Q : ℕ} (n : Fin R → ℕ) (m : Fin Q → ℕ) :
    pairBundle (⊤ : ChainBundle n) (⊤ : ChainBundle m) = (⊤ : ChainBundle (Fin.append n m)) := by
  ext idx
  cases idx using Fin.addCases with
  | left r =>
    rw [pairBundle_castAdd]
    change n r = Fin.append n m (Fin.castAdd Q r)
    simp
  | right q =>
    rw [pairBundle_natAdd]
    change m q = Fin.append n m (Fin.natAdd R q)
    simp

@[simp]
theorem leftProj_bot {R Q : ℕ} (n : Fin R → ℕ) (m : Fin Q → ℕ) :
    leftProj (⊥ : ChainBundle (Fin.append n m)) = (⊥ : ChainBundle n) := by
  ext r
  rfl

@[simp]
theorem rightProj_bot {R Q : ℕ} (n : Fin R → ℕ) (m : Fin Q → ℕ) :
    rightProj (⊥ : ChainBundle (Fin.append n m)) = (⊥ : ChainBundle m) := by
  ext q
  rfl

@[simp]
theorem leftProj_top {R Q : ℕ} (n : Fin R → ℕ) (m : Fin Q → ℕ) :
    leftProj (⊤ : ChainBundle (Fin.append n m)) = (⊤ : ChainBundle n) := by
  ext r
  change ((⊤ : ChainBundle (Fin.append n m)) (Fin.castAdd Q r) : ℕ) = ((⊤ : ChainBundle n) r : ℕ)
  have h1 : ((⊤ : ChainBundle (Fin.append n m)) (Fin.castAdd Q r) : ℕ) =
      Fin.append n m (Fin.castAdd Q r) := rfl
  have h2 : ((⊤ : ChainBundle n) r : ℕ) = n r := rfl
  rw [h1, h2, Fin.append_left]

@[simp]
theorem rightProj_top {R Q : ℕ} (n : Fin R → ℕ) (m : Fin Q → ℕ) :
    rightProj (⊤ : ChainBundle (Fin.append n m)) = (⊤ : ChainBundle m) := by
  ext q
  change ((⊤ : ChainBundle (Fin.append n m)) (Fin.natAdd R q) : ℕ) = ((⊤ : ChainBundle m) q : ℕ)
  have h1 : ((⊤ : ChainBundle (Fin.append n m)) (Fin.natAdd R q) : ℕ) =
      Fin.append n m (Fin.natAdd R q) := rfl
  have h2 : ((⊤ : ChainBundle m) q : ℕ) = m q := rfl
  rw [h1, h2, Fin.append_right]

/-- Order isomorphism `ChainBundle n × ChainBundle m ≃o ChainBundle (Fin.append n m)`. -/
def bundleProdOrderIso {R Q : ℕ} (n : Fin R → ℕ) (m : Fin Q → ℕ) :
    ChainBundle n × ChainBundle m ≃o ChainBundle (Fin.append n m) where
  toFun p := pairBundle p.1 p.2
  invFun w := (leftProj w, rightProj w)
  left_inv p := by ext <;> simp
  right_inv w := pairBundle_leftProj_rightProj w
  map_rel_iff' {p₁ p₂} := by
    constructor
    · intro h
      refine ⟨fun r ↦ ?_, fun q ↦ ?_⟩
      · have hr : (pairBundle p₁.1 p₁.2 (Fin.castAdd Q r) : ℕ) ≤
            (pairBundle p₂.1 p₂.2 (Fin.castAdd Q r) : ℕ) := h (Fin.castAdd Q r)
        simp only [pairBundle_castAdd] at hr
        exact Fin.le_iff_val_le_val.mpr hr
      · have hq : (pairBundle p₁.1 p₁.2 (Fin.natAdd R q) : ℕ) ≤
            (pairBundle p₂.1 p₂.2 (Fin.natAdd R q) : ℕ) := h (Fin.natAdd R q)
        simp only [pairBundle_natAdd] at hq
        exact Fin.le_iff_val_le_val.mpr hq
    · rintro ⟨hu, hv⟩ idx
      cases idx using Fin.addCases with
      | left r =>
        change (pairBundle p₁.1 p₁.2 (Fin.castAdd Q r) : ℕ) ≤
          (pairBundle p₂.1 p₂.2 (Fin.castAdd Q r) : ℕ)
        simp only [pairBundle_castAdd]
        exact hu r
      | right q =>
        change (pairBundle p₁.1 p₁.2 (Fin.natAdd R q) : ℕ) ≤
          (pairBundle p₂.1 p₂.2 (Fin.natAdd R q) : ℕ)
        simp only [pairBundle_natAdd]
        exact hv q

@[simp]
theorem totalSteps_append {R Q : ℕ} (n : Fin R → ℕ) (m : Fin Q → ℕ) :
    totalSteps (Fin.append n m) = totalSteps n + totalSteps m := by
  simp only [totalSteps_def, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

@[simp]
theorem height_pairBundle {R Q : ℕ} {n : Fin R → ℕ} {m : Fin Q → ℕ}
    (u : ChainBundle n) (v : ChainBundle m) :
    height (pairBundle u v) = height u + height v := by
  simp only [height_def, Fin.sum_univ_add, pairBundle_castAdd, pairBundle_natAdd]

theorem height_eq_height_leftProj_add_rightProj {R Q : ℕ} {n : Fin R → ℕ} {m : Fin Q → ℕ}
    (w : ChainBundle (Fin.append n m)) :
    height w = height (leftProj w) + height (rightProj w) := by
  conv_lhs => rw [← pairBundle_leftProj_rightProj w]
  exact height_pairBundle _ _

/-- The natural height function `N` is additively separable: `N_W(u, v) = N_U(u) + N_V(v)`
(`main.tex` line 344). -/
@[simp]
theorem naturalGF_pairBundle {R Q : ℕ} {n : Fin R → ℕ} {m : Fin Q → ℕ}
    (u : ChainBundle n) (v : ChainBundle m) :
    naturalGF (pairBundle u v) = naturalGF u + naturalGF v := by
  simp [naturalGF_apply]

/-- A function `F_W` on `ChainBundle (Fin.append n m)` is additively separable with respect to
`(F_U, F_V)` if `F_W(u, v) = F_U(u) + F_V(v)`. -/
def IsAdditivelySeparable {R Q : ℕ} {n : Fin R → ℕ} {m : Fin Q → ℕ}
    (F_W : ChainBundle (Fin.append n m) → ℝ)
    (F_U : ChainBundle n → ℝ) (F_V : ChainBundle m → ℝ) : Prop :=
  ∀ (u : ChainBundle n) (v : ChainBundle m), F_W (pairBundle u v) = F_U u + F_V v

theorem strictMono_of_additivelySeparable {R Q : ℕ} {n : Fin R → ℕ} {m : Fin Q → ℕ}
    {F_W : ChainBundle (Fin.append n m) → ℝ} {F_U : ChainBundle n → ℝ} {F_V : ChainBundle m → ℝ}
    (hsep : IsAdditivelySeparable F_W F_U F_V) (hU : StrictMono F_U) (hV : StrictMono F_V) :
    StrictMono F_W := by
  intro w₁ w₂ hw
  have hpair : (leftProj w₁, rightProj w₁) < (leftProj w₂, rightProj w₂) := by
    rw [← (bundleProdOrderIso n m).lt_iff_lt]
    change pairBundle (leftProj w₁) (rightProj w₁) < pairBundle (leftProj w₂) (rightProj w₂)
    rw [pairBundle_leftProj_rightProj, pairBundle_leftProj_rightProj]
    exact hw
  rw [← pairBundle_leftProj_rightProj w₁, ← pairBundle_leftProj_rightProj w₂,
    hsep _ _, hsep _ _]
  rcases Prod.lt_iff.mp hpair with ⟨hltU, hleV⟩ | ⟨hleU, hltV⟩
  · exact add_lt_add_of_lt_of_le (hU hltU) (hV.monotone hleV)
  · exact add_lt_add_of_le_of_lt (hU.monotone hleU) (hV hltV)

/-! ### Splicing and Projecting Maximal Chains on `U × V` -/

private theorem mc_step_congr {R : ℕ} {n : Fin R → ℕ} (mc : MaximalChain n)
    {j₁ j₂ : Fin (totalSteps n + 1)} (h : j₁ = j₂) :
    mc.step j₁ = mc.step j₂ :=
  congr_arg mc.step h

/-- Step map splicing a maximal chain `mcU` on `U` followed by `mcV` on `V` inside `U × V`. -/
def spliceStep {R Q : ℕ} {n : Fin R → ℕ} {m : Fin Q → ℕ}
    (mcU : MaximalChain n) (mcV : MaximalChain m)
    (k : Fin (totalSteps (Fin.append n m) + 1)) : ChainBundle (Fin.append n m) :=
  if hk : (k : ℕ) ≤ totalSteps n then
    pairBundle (mcU.step ⟨k, Nat.lt_succ_of_le hk⟩) (⊥ : ChainBundle m)
  else
    pairBundle (⊤ : ChainBundle n)
      (mcV.step ⟨(k : ℕ) - totalSteps n, by
        have hlen := totalSteps_append n m
        have hklt := k.2
        omega⟩)

theorem spliceStep_zero {R Q : ℕ} {n : Fin R → ℕ} {m : Fin Q → ℕ}
    (mcU : MaximalChain n) (mcV : MaximalChain m) :
    spliceStep mcU mcV 0 = ⊥ := by
  rw [spliceStep, dite_eq_left]
  swap
  · simp only [Fin.val_zero]
    exact Nat.zero_le _
  have h0 : (⟨((0 : Fin (totalSteps (Fin.append n m) + 1)) : ℕ),
      Nat.lt_succ_of_le (Nat.zero_le _)⟩ : Fin (totalSteps n + 1)) = 0 := by
    ext
    simp
  rw [mc_step_congr mcU h0, mcU.step_zero, pairBundle_bot_bot]

theorem spliceStep_last {R Q : ℕ} {n : Fin R → ℕ} {m : Fin Q → ℕ}
    (mcU : MaximalChain n) (mcV : MaximalChain m) :
    spliceStep mcU mcV (Fin.last (totalSteps (Fin.append n m))) = ⊤ := by
  have hlen := totalSteps_append n m
  by_cases hm0 : totalSteps m = 0
  · rw [spliceStep, dite_eq_left]
    swap
    · simp only [Fin.val_last]
      omega
    have hlastU : (⟨(Fin.last (totalSteps (Fin.append n m)) : ℕ), by omega⟩ :
        Fin (totalSteps n + 1)) = Fin.last (totalSteps n) := by
      ext
      simp only [Fin.val_last]
      omega
    have hbotV : (⊥ : ChainBundle m) = ⊤ := by
      ext q
      have hmq : m q = 0 := by
        have hle : m q ≤ totalSteps m :=
          Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q)
        omega
      change ((⊥ : ChainBundle m) q : ℕ) = ((⊤ : ChainBundle m) q : ℕ)
      have h0 : ((⊥ : ChainBundle m) q : ℕ) = 0 := rfl
      have ht : ((⊤ : ChainBundle m) q : ℕ) = m q := rfl
      omega
    rw [mc_step_congr mcU hlastU, mcU.step_last, hbotV, pairBundle_top_top]
  · rw [spliceStep, dite_eq_right]
    swap
    · simp only [Fin.val_last]
      omega
    have hlastV : (⟨(Fin.last (totalSteps (Fin.append n m)) : ℕ) - totalSteps n,
        by simp only [Fin.val_last]; omega⟩ : Fin (totalSteps m + 1)) =
        Fin.last (totalSteps m) := by
      ext
      simp only [Fin.val_last]
      omega
    rw [mc_step_congr mcV hlastV, mcV.step_last, pairBundle_top_top]

theorem spliceStep_adj {R Q : ℕ} {n : Fin R → ℕ} {m : Fin Q → ℕ}
    (mcU : MaximalChain n) (mcV : MaximalChain m)
    (k : Fin (totalSteps (Fin.append n m))) :
    IsAdjacent (spliceStep mcU mcV k.castSucc) (spliceStep mcU mcV k.succ) := by
  have hlen := totalSteps_append n m
  by_cases hk : (k : ℕ) + 1 ≤ totalSteps n
  · let kU : Fin (totalSteps n) := ⟨k, by omega⟩
    have hkUc : (⟨(k.castSucc : ℕ), by simp only [Fin.val_castSucc]; omega⟩ :
        Fin (totalSteps n + 1)) = kU.castSucc := rfl
    have hkUs : (⟨(k.succ : ℕ), by simp only [Fin.val_succ]; omega⟩ :
        Fin (totalSteps n + 1)) = kU.succ := rfl
    obtain ⟨r₀, hr₀_val, hr₀_rest⟩ := mcU.step_adj kU
    refine ⟨Fin.castAdd Q r₀, ?_, fun idx hidx ↦ ?_⟩
    · rw [spliceStep, dite_eq_left, spliceStep, dite_eq_left]
      · simp only [mc_step_congr mcU hkUc, mc_step_congr mcU hkUs, pairBundle_castAdd]
        exact hr₀_val
      · simp only [Fin.val_castSucc]
        omega
      · simp only [Fin.val_succ]
        omega
    · ext
      rw [spliceStep, dite_eq_left, spliceStep, dite_eq_left]
      · simp only [mc_step_congr mcU hkUc, mc_step_congr mcU hkUs]
        cases idx using Fin.addCases with
        | left r =>
          simp only [pairBundle_castAdd]
          exact congr_arg Fin.val (hr₀_rest r fun h ↦ hidx (congr_arg (Fin.castAdd Q) h))
        | right q =>
          simp only [pairBundle_natAdd]
      · simp only [Fin.val_castSucc]
        omega
      · simp only [Fin.val_succ]
        omega
  · by_cases hkeq : (k : ℕ) = totalSteps n
    · have hm_pos : 0 < totalSteps m := by
        have hklt := k.2
        omega
      let k0 : Fin (totalSteps m) := ⟨0, hm_pos⟩
      have hlastU : (⟨(k.castSucc : ℕ), by simp only [Fin.val_castSucc]; omega⟩ :
          Fin (totalSteps n + 1)) = Fin.last (totalSteps n) := by
        ext
        simp [hkeq]
      have h0V : (⟨(k.succ : ℕ) - totalSteps n, by simp only [Fin.val_succ]; omega⟩ :
          Fin (totalSteps m + 1)) = k0.succ := by
        ext
        simp only [Fin.val_succ, k0]
        omega
      obtain ⟨q₀, hq₀_val, hq₀_rest⟩ := mcV.step_adj k0
      have hk0c : k0.castSucc = 0 := rfl
      rw [mc_step_congr mcV hk0c, mcV.step_zero] at hq₀_val hq₀_rest
      refine ⟨Fin.natAdd R q₀, ?_, fun idx hidx ↦ ?_⟩
      · rw [spliceStep, dite_eq_right, spliceStep, dite_eq_left]
        · simp only [mc_step_congr mcU hlastU, mcU.step_last, mc_step_congr mcV h0V,
            pairBundle_natAdd]
          exact hq₀_val
        · simp only [Fin.val_castSucc]
          omega
        · simp only [Fin.val_succ]
          omega
      · ext
        rw [spliceStep, dite_eq_right, spliceStep, dite_eq_left]
        · simp only [mc_step_congr mcU hlastU, mcU.step_last, mc_step_congr mcV h0V]
          cases idx using Fin.addCases with
          | left r =>
            simp only [pairBundle_castAdd]
          | right q =>
            simp only [pairBundle_natAdd]
            exact congr_arg Fin.val (hq₀_rest q fun h ↦ hidx (congr_arg (Fin.natAdd R) h))
        · simp only [Fin.val_castSucc]
          omega
        · simp only [Fin.val_succ]
          omega
    · let kV : Fin (totalSteps m) := ⟨(k : ℕ) - totalSteps n, by omega⟩
      have hkVc : (⟨(k.castSucc : ℕ) - totalSteps n, by simp only [Fin.val_castSucc]; omega⟩ :
          Fin (totalSteps m + 1)) = kV.castSucc := by
        ext
        simp [kV]
      have hkVs : (⟨(k.succ : ℕ) - totalSteps n, by simp only [Fin.val_succ]; omega⟩ :
          Fin (totalSteps m + 1)) = kV.succ := by
        ext
        simp only [Fin.val_succ, kV]
        omega
      obtain ⟨q₀, hq₀_val, hq₀_rest⟩ := mcV.step_adj kV
      refine ⟨Fin.natAdd R q₀, ?_, fun idx hidx ↦ ?_⟩
      · rw [spliceStep, dite_eq_right, spliceStep, dite_eq_right]
        · simp only [mc_step_congr mcV hkVc, mc_step_congr mcV hkVs, pairBundle_natAdd]
          exact hq₀_val
        · simp only [Fin.val_castSucc]
          omega
        · simp only [Fin.val_succ]
          omega
      · ext
        rw [spliceStep, dite_eq_right, spliceStep, dite_eq_right]
        · simp only [mc_step_congr mcV hkVc, mc_step_congr mcV hkVs]
          cases idx using Fin.addCases with
          | left r =>
            simp only [pairBundle_castAdd]
          | right q =>
            simp only [pairBundle_natAdd]
            exact congr_arg Fin.val (hq₀_rest q fun h ↦ hidx (congr_arg (Fin.natAdd R) h))
        · simp only [Fin.val_castSucc]
          omega
        · simp only [Fin.val_succ]
          omega

/-- Splice two maximal chains `mcU` in `U` and `mcV` in `V` into a maximal chain in `U × V`
by traversing `mcU × {⊥}` followed by `{⊤} × mcV`. -/
def spliceMaximalChains {R Q : ℕ} {n : Fin R → ℕ} {m : Fin Q → ℕ}
    (mcU : MaximalChain n) (mcV : MaximalChain m) : MaximalChain (Fin.append n m) where
  step := spliceStep mcU mcV
  step_zero := spliceStep_zero mcU mcV
  step_last := spliceStep_last mcU mcV
  step_adj := spliceStep_adj mcU mcV

/-- Along `spliceMaximalChains mcU mcV`, relative divergence of additively separable functions
splits as `\mathcal{D}(F_U \Vert G_U)\vert_{mc_U} + \mathcal{D}(F_V \Vert G_V)\vert_{mc_V}`. -/
theorem relDivAlong_spliceMaximalChains {R Q : ℕ} {n : Fin R → ℕ} {m : Fin Q → ℕ}
    {F_W G_W : ChainBundle (Fin.append n m) → ℝ}
    {F_U G_U : ChainBundle n → ℝ} {F_V G_V : ChainBundle m → ℝ}
    (hF : IsAdditivelySeparable F_W F_U F_V) (hG : IsAdditivelySeparable G_W G_U G_V)
    (mcU : MaximalChain n) (mcV : MaximalChain m) :
    relDivAlong (spliceMaximalChains mcU mcV) F_W G_W =
      relDivAlong mcU F_U G_U + relDivAlong mcV F_V G_V := by
  have hlen := totalSteps_append n m
  rw [relDivAlong_def, chainRelDiv_def]
  have hreindex :
      ∑ k : Fin (totalSteps (Fin.append n m)),
        Real.log (chainIncrement (fun j ↦ F_W ((spliceMaximalChains mcU mcV).step j)) k /
          chainIncrement (fun j ↦ G_W ((spliceMaximalChains mcU mcV).step j)) k) *
        chainIncrement (fun j ↦ F_W ((spliceMaximalChains mcU mcV).step j)) k =
      ∑ k : Fin (totalSteps n + totalSteps m),
        Real.log
          (chainIncrement (fun j ↦ F_W ((spliceMaximalChains mcU mcV).step (Fin.cast (by omega) j)))
            k /
          chainIncrement (fun j ↦ G_W ((spliceMaximalChains mcU mcV).step (Fin.cast (by omega) j)))
            k) *
        chainIncrement (fun j ↦ F_W ((spliceMaximalChains mcU mcV).step (Fin.cast (by omega) j)))
          k := by
    refine Finset.sum_bij (fun k _ ↦ Fin.cast hlen k) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h))
      (fun k _ ↦ ⟨Fin.cast hlen.symm k, Finset.mem_univ _, by ext; simp⟩) (fun _ _ ↦ rfl)
  rw [hreindex, Fin.sum_univ_add, neg_add_rev, add_comm]
  congr 1
  · rw [relDivAlong_def, chainRelDiv_def]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hstepc :
        (spliceMaximalChains mcU mcV).step
          (Fin.cast (by omega) (Fin.castAdd (totalSteps m) k).castSucc) =
        pairBundle (mcU.step k.castSucc) (⊥ : ChainBundle m) := by
      dsimp [spliceMaximalChains]
      rw [spliceStep, dite_eq_left]
      swap
      · simp only [Fin.val_cast, Fin.val_castSucc, Fin.val_castAdd]
        omega
      rfl
    have hsteps :
        (spliceMaximalChains mcU mcV).step
          (Fin.cast (by omega) (Fin.castAdd (totalSteps m) k).succ) =
        pairBundle (mcU.step k.succ) (⊥ : ChainBundle m) := by
      dsimp [spliceMaximalChains]
      rw [spliceStep, dite_eq_left]
      swap
      · simp only [Fin.val_cast, Fin.val_succ, Fin.val_castAdd]
        omega
      rfl
    have hincF : chainIncrement
        (fun j ↦ F_W ((spliceMaximalChains mcU mcV).step (Fin.cast (by omega) j)))
        (Fin.castAdd (totalSteps m) k) =
        chainIncrement (fun j ↦ F_U (mcU.step j)) k := by
      rw [chainIncrement_apply, hsteps, hstepc, hF, hF, chainIncrement_apply]
      ring
    have hincG : chainIncrement
        (fun j ↦ G_W ((spliceMaximalChains mcU mcV).step (Fin.cast (by omega) j)))
        (Fin.castAdd (totalSteps m) k) =
        chainIncrement (fun j ↦ G_U (mcU.step j)) k := by
      rw [chainIncrement_apply, hsteps, hstepc, hG, hG, chainIncrement_apply]
      ring
    rw [hincF, hincG]
  · rw [relDivAlong_def, chainRelDiv_def]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hstepc :
        (spliceMaximalChains mcU mcV).step
          (Fin.cast (by omega) (Fin.natAdd (totalSteps n) j).castSucc) =
        pairBundle (⊤ : ChainBundle n) (mcV.step j.castSucc) := by
      dsimp [spliceMaximalChains]
      by_cases hj0 : (j : ℕ) = 0
      · rw [spliceStep, dite_eq_left]
        swap
        · simp only [Fin.val_cast, Fin.val_castSucc, Fin.val_natAdd, hj0, add_zero, le_refl]
        have h0V : j.castSucc = 0 := by
          ext
          exact hj0
        congr 1
        · rw [← mcU.step_last]
          congr 1
          ext
          simp only [Fin.val_cast, Fin.val_castSucc, Fin.val_natAdd, Fin.val_last, hj0, add_zero]
        · exact ((mc_step_congr mcV h0V).trans mcV.step_zero).symm
      · rw [spliceStep, dite_eq_right]
        swap
        · simp only [Fin.val_cast, Fin.val_castSucc, Fin.val_natAdd]
          omega
        congr 2
        ext
        simp only [Fin.val_cast, Fin.val_castSucc, Fin.val_natAdd]
        omega
    have hsteps :
        (spliceMaximalChains mcU mcV).step
          (Fin.cast (by omega) (Fin.natAdd (totalSteps n) j).succ) =
        pairBundle (⊤ : ChainBundle n) (mcV.step j.succ) := by
      dsimp [spliceMaximalChains]
      rw [spliceStep, dite_eq_right]
      swap
      · simp only [Fin.val_cast, Fin.val_succ, Fin.val_natAdd]
        omega
      congr 2
      ext
      simp only [Fin.val_cast, Fin.val_succ, Fin.val_natAdd]
      omega
    have hincF : chainIncrement
        (fun j' ↦ F_W ((spliceMaximalChains mcU mcV).step (Fin.cast (by omega) j')))
        (Fin.natAdd (totalSteps n) j) =
        chainIncrement (fun j' ↦ F_V (mcV.step j')) j := by
      rw [chainIncrement_apply, hsteps, hstepc, hF, hF, chainIncrement_apply]
      ring
    have hincG : chainIncrement
        (fun j' ↦ G_W ((spliceMaximalChains mcU mcV).step (Fin.cast (by omega) j')))
        (Fin.natAdd (totalSteps n) j) =
        chainIncrement (fun j' ↦ G_V (mcV.step j')) j := by
      rw [chainIncrement_apply, hsteps, hstepc, hG, hG, chainIncrement_apply]
      ring
    rw [hincF, hincG]

/-- Classification of a step `s : Fin (totalSteps (Fin.append n m))` of a maximal chain `mc`
in `U × V`: either a `U`-step (`IsAdjacent (leftProj _) (leftProj _)` and `rightProj` fixed)
or a `V`-step (`leftProj` fixed and `IsAdjacent (rightProj _) (rightProj _)`). -/
private theorem step_dichotomy {R Q : ℕ} {n : Fin R → ℕ} {m : Fin Q → ℕ}
    (mc : MaximalChain (Fin.append n m)) (s : Fin (totalSteps (Fin.append n m))) :
    (IsAdjacent (leftProj (mc.step s.castSucc)) (leftProj (mc.step s.succ)) ∧
      rightProj (mc.step s.succ) = rightProj (mc.step s.castSucc)) ∨
    (leftProj (mc.step s.succ) = leftProj (mc.step s.castSucc) ∧
      IsAdjacent (rightProj (mc.step s.castSucc)) (rightProj (mc.step s.succ))) := by
  obtain ⟨idx₀, hidx₀_val, hidx₀_rest⟩ := mc.step_adj s
  cases idx₀ using Fin.addCases with
  | left r₀ =>
    left
    refine ⟨⟨r₀, ?_, fun r hr ↦ ?_⟩, ?_⟩
    · change (mc.step s.succ (Fin.castAdd Q r₀) : ℕ) =
        (mc.step s.castSucc (Fin.castAdd Q r₀) : ℕ) + 1
      exact hidx₀_val
    · ext
      change (mc.step s.succ (Fin.castAdd Q r) : ℕ) = (mc.step s.castSucc (Fin.castAdd Q r) : ℕ)
      exact congr_arg Fin.val (hidx₀_rest (Fin.castAdd Q r) fun h ↦
        hr (Fin.ext (by
          have hv := congr_arg Fin.val h
          simp only [Fin.val_castAdd] at hv
          exact hv)))
    · ext q
      change (mc.step s.succ (Fin.natAdd R q) : ℕ) = (mc.step s.castSucc (Fin.natAdd R q) : ℕ)
      exact congr_arg Fin.val (hidx₀_rest (Fin.natAdd R q) (by
        intro h
        have := congr_arg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega))
  | right q₀ =>
    right
    refine ⟨?_, ⟨q₀, ?_, fun q hq ↦ ?_⟩⟩
    · ext r
      change (mc.step s.succ (Fin.castAdd Q r) : ℕ) = (mc.step s.castSucc (Fin.castAdd Q r) : ℕ)
      exact congr_arg Fin.val (hidx₀_rest (Fin.castAdd Q r) (by
        intro h
        have := congr_arg Fin.val h
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this
        omega))
    · change (mc.step s.succ (Fin.natAdd R q₀) : ℕ) =
        (mc.step s.castSucc (Fin.natAdd R q₀) : ℕ) + 1
      exact hidx₀_val
    · ext
      change (mc.step s.succ (Fin.natAdd R q) : ℕ) = (mc.step s.castSucc (Fin.natAdd R q) : ℕ)
      exact congr_arg Fin.val (hidx₀_rest (Fin.natAdd R q) fun h ↦
        hq (Fin.ext (by
          have hv := congr_arg Fin.val h
          simp only [Fin.val_natAdd] at hv
          omega)))

theorem hitLeftHeight_exists {R Q : ℕ} {n : Fin R → ℕ} {m : Fin Q → ℕ}
    (mc : MaximalChain (Fin.append n m)) (a : Fin (totalSteps n + 1)) :
    ∃ k : ℕ, ∃ hk : k < totalSteps (Fin.append n m) + 1,
      height (leftProj (mc.step ⟨k, hk⟩)) = (a : ℕ) := by
  have hex : ∃ k : Fin (totalSteps (Fin.append n m) + 1),
      height (leftProj (mc.step k)) = (a : ℕ) := by
    induction a using Fin.inductionOn with
    | zero =>
      refine ⟨0, ?_⟩
      rw [mc.step_zero, leftProj_bot, height_bot, Fin.val_zero]
    | succ a' ih =>
      obtain ⟨k₀, hk₀⟩ := ih
      simp only [Fin.val_castSucc] at hk₀
      simp only [Fin.val_succ]
      have hlast_h : height (leftProj (mc.step (Fin.last (totalSteps (Fin.append n m))))) =
          totalSteps n := by
        rw [mc.step_last, leftProj_top, height_top]
      have hk₀_le : (k₀ : ℕ) ≤ totalSteps (Fin.append n m) := Nat.lt_succ_iff.mp k₀.isLt
      have hmon : ∀ d : ℕ, ∀ hd : (k₀ : ℕ) + d ≤ totalSteps (Fin.append n m),
          (∃ d' : ℕ, ∃ hd' : d' ≤ d,
            height (leftProj (mc.step ⟨(k₀ : ℕ) + d', by omega⟩)) = (a' : ℕ) + 1) ∨
          height (leftProj (mc.step ⟨(k₀ : ℕ) + d, Nat.lt_succ_of_le hd⟩)) = (a' : ℕ) := by
        intro d hd
        induction d with
        | zero =>
          right
          have hz : (⟨(k₀ : ℕ) + 0, Nat.lt_succ_of_le hd⟩ :
              Fin (totalSteps (Fin.append n m) + 1)) = k₀ := by
            ext
            simp
          rw [mc_step_congr mc hz]
          exact hk₀
        | succ d' ihd =>
          rcases ihd (by omega) with ⟨d'', hd'', heq''⟩ | heq'
          · exact Or.inl ⟨d'', Nat.le_succ_of_le hd'', heq''⟩
          · let s : Fin (totalSteps (Fin.append n m)) := ⟨(k₀ : ℕ) + d', by omega⟩
            have hsc : s.castSucc = ⟨(k₀ : ℕ) + d', by omega⟩ := rfl
            have hss : s.succ = ⟨(k₀ : ℕ) + (d' + 1), Nat.lt_succ_of_le hd⟩ := by
              ext
              simp only [Fin.val_succ, s]
              omega
            rcases step_dichotomy mc s with ⟨hadj, _⟩ | ⟨heq, _⟩
            · left
              refine ⟨d' + 1, le_refl _, ?_⟩
              have hh := hadj.height_succ
              rw [mc_step_congr mc hss, mc_step_congr mc hsc] at hh
              omega
            · right
              rw [mc_step_congr mc hss, mc_step_congr mc hsc] at heq
              rw [heq, heq']
      have hadd : (k₀ : ℕ) + (totalSteps (Fin.append n m) - (k₀ : ℕ)) =
          totalSteps (Fin.append n m) := Nat.add_sub_of_le hk₀_le
      have hlast_idx : (⟨(k₀ : ℕ) + (totalSteps (Fin.append n m) - (k₀ : ℕ)),
          Nat.lt_succ_of_le (le_of_eq hadd)⟩ :
          Fin (totalSteps (Fin.append n m) + 1)) = Fin.last (totalSteps (Fin.append n m)) := by
        ext
        exact hadd
      have htop_val : height (leftProj (mc.step ⟨(k₀ : ℕ) +
          (totalSteps (Fin.append n m) - (k₀ : ℕ)),
          Nat.lt_succ_of_le (le_of_eq hadd)⟩)) = totalSteps n := by
        rw [mc_step_congr mc hlast_idx, hlast_h]
      have ha'lt : (a' : ℕ) < totalSteps n := a'.isLt
      rcases hmon (totalSteps (Fin.append n m) - (k₀ : ℕ)) (le_of_eq hadd) with
        ⟨d', hd', heq'⟩ | hbad
      · exact ⟨⟨(k₀ : ℕ) + d', by omega⟩, heq'⟩
      · omega
  obtain ⟨k, hk⟩ := hex
  exact ⟨k, k.isLt, hk⟩

/-- First hitting time `τ_U(a) : Fin (totalSteps (Fin.append n m) + 1)` at which
`height (leftProj (mc.step k)) = a`. -/
noncomputable def hitLeftHeight {R Q : ℕ} {n : Fin R → ℕ} {m : Fin Q → ℕ}
    (mc : MaximalChain (Fin.append n m)) (a : Fin (totalSteps n + 1)) :
    Fin (totalSteps (Fin.append n m) + 1) :=
  ⟨@Nat.find _ (Classical.decPred _) (hitLeftHeight_exists mc a),
    (@Nat.find_spec _ (Classical.decPred _) (hitLeftHeight_exists mc a)).1⟩

private theorem hitLeftHeight_spec {R Q : ℕ} {n : Fin R → ℕ} {m : Fin Q → ℕ}
    (mc : MaximalChain (Fin.append n m)) (a : Fin (totalSteps n + 1)) :
    height (leftProj (mc.step (hitLeftHeight mc a))) = (a : ℕ) ∧
      ∀ k : Fin (totalSteps (Fin.append n m) + 1),
        height (leftProj (mc.step k)) = (a : ℕ) → (hitLeftHeight mc a : ℕ) ≤ (k : ℕ) := by
  unfold hitLeftHeight
  exact ⟨(@Nat.find_spec _ (Classical.decPred _) (hitLeftHeight_exists mc a)).2,
    fun k hk ↦ @Nat.find_min' _ (Classical.decPred _) (hitLeftHeight_exists mc a) k ⟨k.isLt, hk⟩⟩

theorem hitRightHeight_exists {R Q : ℕ} {n : Fin R → ℕ} {m : Fin Q → ℕ}
    (mc : MaximalChain (Fin.append n m)) (b : Fin (totalSteps m + 1)) :
    ∃ k : ℕ, ∃ hk : k < totalSteps (Fin.append n m) + 1,
      height (rightProj (mc.step ⟨k, hk⟩)) = (b : ℕ) := by
  have hex : ∃ k : Fin (totalSteps (Fin.append n m) + 1),
      height (rightProj (mc.step k)) = (b : ℕ) := by
    induction b using Fin.inductionOn with
    | zero =>
      refine ⟨0, ?_⟩
      rw [mc.step_zero, rightProj_bot, height_bot, Fin.val_zero]
    | succ b' ih =>
      obtain ⟨k₀, hk₀⟩ := ih
      simp only [Fin.val_castSucc] at hk₀
      simp only [Fin.val_succ]
      have hlast_h : height (rightProj (mc.step (Fin.last (totalSteps (Fin.append n m))))) =
          totalSteps m := by
        rw [mc.step_last, rightProj_top, height_top]
      have hk₀_le : (k₀ : ℕ) ≤ totalSteps (Fin.append n m) := Nat.lt_succ_iff.mp k₀.isLt
      have hmon : ∀ d : ℕ, ∀ hd : (k₀ : ℕ) + d ≤ totalSteps (Fin.append n m),
          (∃ d' : ℕ, ∃ hd' : d' ≤ d,
            height (rightProj (mc.step ⟨(k₀ : ℕ) + d', by omega⟩)) = (b' : ℕ) + 1) ∨
          height (rightProj (mc.step ⟨(k₀ : ℕ) + d, Nat.lt_succ_of_le hd⟩)) = (b' : ℕ) := by
        intro d hd
        induction d with
        | zero =>
          right
          have hz : (⟨(k₀ : ℕ) + 0, Nat.lt_succ_of_le hd⟩ :
              Fin (totalSteps (Fin.append n m) + 1)) = k₀ := by
            ext
            simp
          rw [mc_step_congr mc hz]
          exact hk₀
        | succ d' ihd =>
          rcases ihd (by omega) with ⟨d'', hd'', heq''⟩ | heq'
          · exact Or.inl ⟨d'', Nat.le_succ_of_le hd'', heq''⟩
          · let s : Fin (totalSteps (Fin.append n m)) := ⟨(k₀ : ℕ) + d', by omega⟩
            have hsc : s.castSucc = ⟨(k₀ : ℕ) + d', by omega⟩ := rfl
            have hss : s.succ = ⟨(k₀ : ℕ) + (d' + 1), Nat.lt_succ_of_le hd⟩ := by
              ext
              simp only [Fin.val_succ, s]
              omega
            rcases step_dichotomy mc s with ⟨_, heq⟩ | ⟨_, hadj⟩
            · right
              rw [mc_step_congr mc hss, mc_step_congr mc hsc] at heq
              rw [heq, heq']
            · left
              refine ⟨d' + 1, le_refl _, ?_⟩
              have hh := hadj.height_succ
              rw [mc_step_congr mc hss, mc_step_congr mc hsc] at hh
              omega
      have hadd : (k₀ : ℕ) + (totalSteps (Fin.append n m) - (k₀ : ℕ)) =
          totalSteps (Fin.append n m) := Nat.add_sub_of_le hk₀_le
      have hlast_idx : (⟨(k₀ : ℕ) + (totalSteps (Fin.append n m) - (k₀ : ℕ)),
          Nat.lt_succ_of_le (le_of_eq hadd)⟩ :
          Fin (totalSteps (Fin.append n m) + 1)) = Fin.last (totalSteps (Fin.append n m)) := by
        ext
        exact hadd
      have htop_val : height (rightProj (mc.step ⟨(k₀ : ℕ) +
          (totalSteps (Fin.append n m) - (k₀ : ℕ)),
          Nat.lt_succ_of_le (le_of_eq hadd)⟩)) = totalSteps m := by
        rw [mc_step_congr mc hlast_idx, hlast_h]
      have hb'lt : (b' : ℕ) < totalSteps m := b'.isLt
      rcases hmon (totalSteps (Fin.append n m) - (k₀ : ℕ)) (le_of_eq hadd) with
        ⟨d', hd', heq'⟩ | hbad
      · exact ⟨⟨(k₀ : ℕ) + d', by omega⟩, heq'⟩
      · omega
  obtain ⟨k, hk⟩ := hex
  exact ⟨k, k.isLt, hk⟩

/-- First hitting time `τ_V(b) : Fin (totalSteps (Fin.append n m) + 1)` at which
`height (rightProj (mc.step k)) = b`. -/
noncomputable def hitRightHeight {R Q : ℕ} {n : Fin R → ℕ} {m : Fin Q → ℕ}
    (mc : MaximalChain (Fin.append n m)) (b : Fin (totalSteps m + 1)) :
    Fin (totalSteps (Fin.append n m) + 1) :=
  ⟨@Nat.find _ (Classical.decPred _) (hitRightHeight_exists mc b),
    (@Nat.find_spec _ (Classical.decPred _) (hitRightHeight_exists mc b)).1⟩

private theorem hitRightHeight_spec {R Q : ℕ} {n : Fin R → ℕ} {m : Fin Q → ℕ}
    (mc : MaximalChain (Fin.append n m)) (b : Fin (totalSteps m + 1)) :
    height (rightProj (mc.step (hitRightHeight mc b))) = (b : ℕ) ∧
      ∀ k : Fin (totalSteps (Fin.append n m) + 1),
        height (rightProj (mc.step k)) = (b : ℕ) → (hitRightHeight mc b : ℕ) ≤ (k : ℕ) := by
  unfold hitRightHeight
  exact ⟨(@Nat.find_spec _ (Classical.decPred _) (hitRightHeight_exists mc b)).2,
    fun k hk ↦ @Nat.find_min' _ (Classical.decPred _) (hitRightHeight_exists mc b) k ⟨k.isLt, hk⟩⟩

/-- Left projection maximal chain `MC_U` extracted from a maximal chain `MC` in `U × V`. -/
noncomputable def projLeftMaximalChain {R Q : ℕ} {n : Fin R → ℕ} {m : Fin Q → ℕ}
    (mc : MaximalChain (Fin.append n m)) : MaximalChain n where
  step a := leftProj (mc.step (hitLeftHeight mc a))
  step_zero := by
    have h0 : hitLeftHeight mc 0 = 0 := by
      ext
      have hmin := (hitLeftHeight_spec mc 0).2 0 (by
        rw [mc.step_zero, leftProj_bot, height_bot, Fin.val_zero])
      simp only [Fin.val_zero] at hmin ⊢
      omega
    rw [h0, mc.step_zero, leftProj_bot]
  step_last := by
    have hh := (hitLeftHeight_spec mc (Fin.last (totalSteps n))).1
    simp only [Fin.val_last] at hh
    ext r
    have hsum_eq : ∑ i : Fin R,
        (leftProj (mc.step (hitLeftHeight mc (Fin.last (totalSteps n)))) i : ℕ) =
        ∑ i : Fin R, n i := hh
    have hpt : ∀ i ∈ (Finset.univ : Finset (Fin R)),
        (leftProj (mc.step (hitLeftHeight mc (Fin.last (totalSteps n)))) i : ℕ) = n i :=
      (Finset.sum_eq_sum_iff_of_le fun i _ ↦ Nat.lt_succ_iff.mp ((leftProj _ i).isLt)).mp hsum_eq
    change (leftProj (mc.step (hitLeftHeight mc (Fin.last (totalSteps n)))) r : ℕ) = n r
    exact hpt r (Finset.mem_univ r)
  step_adj a := by
    let k1 := hitLeftHeight mc a.succ
    have hk1_h : height (leftProj (mc.step k1)) = (a : ℕ) + 1 := by
      simpa [k1] using (hitLeftHeight_spec mc a.succ).1
    have hk1_pos : 0 < (k1 : ℕ) := by
      by_contra h0
      have hk10 : k1 = 0 := by
        ext
        simp only [Fin.val_zero]
        omega
      rw [hk10, mc.step_zero, leftProj_bot, height_bot] at hk1_h
      omega
    let s : Fin (totalSteps (Fin.append n m)) := ⟨(k1 : ℕ) - 1, by
      have := k1.isLt
      omega⟩
    have hs_succ : s.succ = k1 := by
      ext
      simp only [Fin.val_succ, s]
      omega
    rcases step_dichotomy mc s with ⟨hadj, _⟩ | ⟨heq, _⟩
    · rw [hs_succ] at hadj
      have hsc_h : height (leftProj (mc.step s.castSucc)) = (a : ℕ) := by
        have := hadj.height_succ
        omega
      have hle1 : (hitLeftHeight mc a.castSucc : ℕ) ≤ (s.castSucc : ℕ) :=
        (hitLeftHeight_spec mc a.castSucc).2 s.castSucc hsc_h
      have hle2 : ∀ j : ℕ, (hitLeftHeight mc a.castSucc : ℕ) ≤ j →
          ∀ hj2 : j ≤ (s.castSucc : ℕ),
          leftProj (mc.step ⟨j, Nat.lt_of_le_of_lt hj2 s.castSucc.isLt⟩) =
            leftProj (mc.step (hitLeftHeight mc a.castSucc)) := by
        intro j hj1 hj2
        have hheight_j :
            height (leftProj (mc.step ⟨j, Nat.lt_of_le_of_lt hj2 s.castSucc.isLt⟩)) =
              (a : ℕ) := by
          have hm1 : height (leftProj (mc.step (hitLeftHeight mc a.castSucc))) ≤
              height (leftProj (mc.step ⟨j, Nat.lt_of_le_of_lt hj2 s.castSucc.isLt⟩)) := by
            have hstep_le : (hitLeftHeight mc a.castSucc : Fin (totalSteps (Fin.append n m) + 1)) ≤
                ⟨j, Nat.lt_of_le_of_lt hj2 s.castSucc.isLt⟩ := Fin.le_iff_val_le_val.mpr hj1
            have hw_le := mc.strictMono_step.monotone hstep_le
            exact height_strictMono.monotone fun r ↦ by
              simpa [leftProj] using hw_le (Fin.castAdd Q r)
          have hm2 :
              height (leftProj (mc.step ⟨j, Nat.lt_of_le_of_lt hj2 s.castSucc.isLt⟩)) ≤
              height (leftProj (mc.step s.castSucc)) := by
            have hstep_le : (⟨j, Nat.lt_of_le_of_lt hj2 s.castSucc.isLt⟩ :
                Fin (totalSteps (Fin.append n m) + 1)) ≤ s.castSucc :=
              Fin.le_iff_val_le_val.mpr hj2
            have hw_le := mc.strictMono_step.monotone hstep_le
            exact height_strictMono.monotone fun r ↦ by
              simpa [leftProj] using hw_le (Fin.castAdd Q r)
          have ha0 := (hitLeftHeight_spec mc a.castSucc).1
          simp only [Fin.val_castSucc] at ha0
          omega
        have hle_pt : leftProj (mc.step (hitLeftHeight mc a.castSucc)) ≤
            leftProj (mc.step ⟨j, Nat.lt_of_le_of_lt hj2 s.castSucc.isLt⟩) := by
          have hstep_le : (hitLeftHeight mc a.castSucc : Fin (totalSteps (Fin.append n m) + 1)) ≤
              ⟨j, Nat.lt_of_le_of_lt hj2 s.castSucc.isLt⟩ := Fin.le_iff_val_le_val.mpr hj1
          have hw_le := mc.strictMono_step.monotone hstep_le
          intro r
          simpa [leftProj] using hw_le (Fin.castAdd Q r)
        by_contra hne
        have hlt_pt : leftProj (mc.step (hitLeftHeight mc a.castSucc)) <
            leftProj (mc.step ⟨j, Nat.lt_of_le_of_lt hj2 s.castSucc.isLt⟩) :=
          lt_of_le_of_ne hle_pt (Ne.symm hne)
        have hlt_h := height_strictMono hlt_pt
        have ha0 := (hitLeftHeight_spec mc a.castSucc).1
        simp only [Fin.val_castSucc] at ha0
        omega
      have hsc_eq : leftProj (mc.step s.castSucc) =
          leftProj (mc.step (hitLeftHeight mc a.castSucc)) := by
        have h1 := hle2 (s.castSucc : ℕ) hle1 (le_refl _)
        have hsc : (⟨(s.castSucc : ℕ), Nat.lt_of_le_of_lt (le_refl _) s.castSucc.isLt⟩ :
            Fin (totalSteps (Fin.append n m) + 1)) = s.castSucc := by
          ext
          rfl
        rwa [mc_step_congr mc hsc] at h1
      rw [← hsc_eq]
      exact hadj
    · exfalso
      rw [hs_succ] at heq
      have hsc_h : height (leftProj (mc.step s.castSucc)) = (a : ℕ) + 1 := by
        rw [← heq, hk1_h]
      have hmin := (hitLeftHeight_spec mc a.succ).2 s.castSucc hsc_h
      change (k1 : ℕ) ≤ (s.castSucc : ℕ) at hmin
      simp only [Fin.val_castSucc, s] at hmin
      omega

/-- Right projection maximal chain `MC_V` extracted from a maximal chain `MC` in `U × V`. -/
noncomputable def projRightMaximalChain {R Q : ℕ} {n : Fin R → ℕ} {m : Fin Q → ℕ}
    (mc : MaximalChain (Fin.append n m)) : MaximalChain m where
  step b := rightProj (mc.step (hitRightHeight mc b))
  step_zero := by
    have h0 : hitRightHeight mc 0 = 0 := by
      ext
      have hmin := (hitRightHeight_spec mc 0).2 0 (by
        rw [mc.step_zero, rightProj_bot, height_bot, Fin.val_zero])
      simp only [Fin.val_zero] at hmin ⊢
      omega
    rw [h0, mc.step_zero, rightProj_bot]
  step_last := by
    have hh := (hitRightHeight_spec mc (Fin.last (totalSteps m))).1
    simp only [Fin.val_last] at hh
    ext q
    have hsum_eq : ∑ i : Fin Q,
        (rightProj (mc.step (hitRightHeight mc (Fin.last (totalSteps m)))) i : ℕ) =
        ∑ i : Fin Q, m i := hh
    have hpt : ∀ i ∈ (Finset.univ : Finset (Fin Q)),
        (rightProj (mc.step (hitRightHeight mc (Fin.last (totalSteps m)))) i : ℕ) = m i :=
      (Finset.sum_eq_sum_iff_of_le fun i _ ↦ Nat.lt_succ_iff.mp ((rightProj _ i).isLt)).mp hsum_eq
    change (rightProj (mc.step (hitRightHeight mc (Fin.last (totalSteps m)))) q : ℕ) = m q
    exact hpt q (Finset.mem_univ q)
  step_adj b := by
    let k1 := hitRightHeight mc b.succ
    have hk1_h : height (rightProj (mc.step k1)) = (b : ℕ) + 1 := by
      simpa [k1] using (hitRightHeight_spec mc b.succ).1
    have hk1_pos : 0 < (k1 : ℕ) := by
      by_contra h0
      have hk10 : k1 = 0 := by
        ext
        simp only [Fin.val_zero]
        omega
      rw [hk10, mc.step_zero, rightProj_bot, height_bot] at hk1_h
      omega
    let s : Fin (totalSteps (Fin.append n m)) := ⟨(k1 : ℕ) - 1, by
      have := k1.isLt
      omega⟩
    have hs_succ : s.succ = k1 := by
      ext
      simp only [Fin.val_succ, s]
      omega
    rcases step_dichotomy mc s with ⟨_, heq⟩ | ⟨_, hadj⟩
    · exfalso
      rw [hs_succ] at heq
      have hsc_h : height (rightProj (mc.step s.castSucc)) = (b : ℕ) + 1 := by
        rw [← heq, hk1_h]
      have hmin := (hitRightHeight_spec mc b.succ).2 s.castSucc hsc_h
      change (k1 : ℕ) ≤ (s.castSucc : ℕ) at hmin
      simp only [Fin.val_castSucc, s] at hmin
      omega
    · rw [hs_succ] at hadj
      have hsc_h : height (rightProj (mc.step s.castSucc)) = (b : ℕ) := by
        have := hadj.height_succ
        omega
      have hle1 : (hitRightHeight mc b.castSucc : ℕ) ≤ (s.castSucc : ℕ) :=
        (hitRightHeight_spec mc b.castSucc).2 s.castSucc hsc_h
      have hle_pt : rightProj (mc.step (hitRightHeight mc b.castSucc)) ≤
          rightProj (mc.step s.castSucc) := by
        have hstep_le : (hitRightHeight mc b.castSucc : Fin (totalSteps (Fin.append n m) + 1)) ≤
            s.castSucc := Fin.le_iff_val_le_val.mpr hle1
        have hw_le := mc.strictMono_step.monotone hstep_le
        intro q
        simpa [rightProj] using hw_le (Fin.natAdd R q)
      have hsc_eq : rightProj (mc.step s.castSucc) =
          rightProj (mc.step (hitRightHeight mc b.castSucc)) := by
        by_contra hne
        have hlt_pt := lt_of_le_of_ne hle_pt (Ne.symm hne)
        have hlt_h := height_strictMono hlt_pt
        have hb0 := (hitRightHeight_spec mc b.castSucc).1
        simp only [Fin.val_castSucc] at hb0
        omega
      rw [← hsc_eq]
      exact hadj

/-- Along any maximal chain `mc` in `U × V`, relative divergence of additively separable
functions splits into the sum along `projLeftMaximalChain mc` and `projRightMaximalChain mc`
(`main.tex` line 365). -/
theorem relDivAlong_addSeparable {R Q : ℕ} {n : Fin R → ℕ} {m : Fin Q → ℕ}
    {F_W G_W : ChainBundle (Fin.append n m) → ℝ}
    {F_U G_U : ChainBundle n → ℝ} {F_V G_V : ChainBundle m → ℝ}
    (hF : IsAdditivelySeparable F_W F_U F_V) (hG : IsAdditivelySeparable G_W G_U G_V)
    (mc : MaximalChain (Fin.append n m)) :
    relDivAlong mc F_W G_W =
      relDivAlong (projLeftMaximalChain mc) F_U G_U +
        relDivAlong (projRightMaximalChain mc) F_V G_V := by
  let leftStep : Fin (totalSteps n) → Fin (totalSteps (Fin.append n m)) := fun a ↦
    ⟨(hitLeftHeight mc a.succ : ℕ) - 1, by
      have ha : (a : ℕ) < totalSteps n := a.isLt
      have hlen := totalSteps_append n m
      have h1 : (hitLeftHeight mc a.succ : ℕ) < totalSteps (Fin.append n m) + 1 :=
        (hitLeftHeight mc a.succ).isLt
      omega⟩
  let rightStep : Fin (totalSteps m) → Fin (totalSteps (Fin.append n m)) := fun b ↦
    ⟨(hitRightHeight mc b.succ : ℕ) - 1, by
      have hb : (b : ℕ) < totalSteps m := b.isLt
      have hlen := totalSteps_append n m
      have h1 : (hitRightHeight mc b.succ : ℕ) < totalSteps (Fin.append n m) + 1 :=
        (hitRightHeight mc b.succ).isLt
      omega⟩
  have hleft_succ : ∀ a : Fin (totalSteps n), (leftStep a).succ = hitLeftHeight mc a.succ := by
    intro a
    have hk1_h : height (leftProj (mc.step (hitLeftHeight mc a.succ))) = (a : ℕ) + 1 :=
      (hitLeftHeight_spec mc a.succ).1
    have hk1_pos : 0 < (hitLeftHeight mc a.succ : ℕ) := by
      by_contra h0
      have hk0 : hitLeftHeight mc a.succ = 0 := by
        ext
        simp only [Fin.val_zero]
        omega
      rw [hk0, mc.step_zero, leftProj_bot, height_bot] at hk1_h
      omega
    ext
    simp only [Fin.val_succ, leftStep]
    omega
  have hright_succ : ∀ b : Fin (totalSteps m), (rightStep b).succ = hitRightHeight mc b.succ := by
    intro b
    have hk1_h : height (rightProj (mc.step (hitRightHeight mc b.succ))) = (b : ℕ) + 1 :=
      (hitRightHeight_spec mc b.succ).1
    have hk1_pos : 0 < (hitRightHeight mc b.succ : ℕ) := by
      by_contra h0
      have hk0 : hitRightHeight mc b.succ = 0 := by
        ext
        simp only [Fin.val_zero]
        omega
      rw [hk0, mc.step_zero, rightProj_bot, height_bot] at hk1_h
      omega
    ext
    simp only [Fin.val_succ, rightStep]
    omega
  have hleft_isU : ∀ a : Fin (totalSteps n),
      IsAdjacent (leftProj (mc.step (leftStep a).castSucc)) (leftProj (mc.step (leftStep a).succ)) ∧
        rightProj (mc.step (leftStep a).succ) = rightProj (mc.step (leftStep a).castSucc) := by
    intro a
    rcases step_dichotomy mc (leftStep a) with hU | ⟨heq, _⟩
    · exact hU
    · exfalso
      rw [hleft_succ a] at heq
      have hsc_h : height (leftProj (mc.step (leftStep a).castSucc)) = (a : ℕ) + 1 := by
        rw [← heq]
        exact (hitLeftHeight_spec mc a.succ).1
      have hmin := (hitLeftHeight_spec mc a.succ).2 (leftStep a).castSucc hsc_h
      have hs := hleft_succ a
      have hval := congr_arg Fin.val hs
      simp only [Fin.val_succ] at hval
      simp only [Fin.val_castSucc] at hmin
      omega
  have hright_isV : ∀ b : Fin (totalSteps m),
      leftProj (mc.step (rightStep b).succ) = leftProj (mc.step (rightStep b).castSucc) ∧
        IsAdjacent (rightProj (mc.step (rightStep b).castSucc))
          (rightProj (mc.step (rightStep b).succ)) := by
    intro b
    rcases step_dichotomy mc (rightStep b) with ⟨_, heq⟩ | hV
    · exfalso
      rw [hright_succ b] at heq
      have hsc_h : height (rightProj (mc.step (rightStep b).castSucc)) = (b : ℕ) + 1 := by
        rw [← heq]
        exact (hitRightHeight_spec mc b.succ).1
      have hmin := (hitRightHeight_spec mc b.succ).2 (rightStep b).castSucc hsc_h
      have hs := hright_succ b
      have hval := congr_arg Fin.val hs
      simp only [Fin.val_succ] at hval
      simp only [Fin.val_castSucc] at hmin
      omega
    · exact hV
  have hleft_inj : Function.Injective leftStep := by
    intro a₁ a₂ h
    have h1 := (hitLeftHeight_spec mc a₁.succ).1
    have h2 := (hitLeftHeight_spec mc a₂.succ).1
    rw [← hleft_succ a₁, h, hleft_succ a₂, h2] at h1
    exact Fin.ext (by simp only [Fin.val_succ] at h1; omega)
  have hright_inj : Function.Injective rightStep := by
    intro b₁ b₂ h
    have h1 := (hitRightHeight_spec mc b₁.succ).1
    have h2 := (hitRightHeight_spec mc b₂.succ).1
    rw [← hright_succ b₁, h, hright_succ b₂, h2] at h1
    exact Fin.ext (by simp only [Fin.val_succ] at h1; omega)
  have hdisj : Disjoint (Finset.univ.image leftStep) (Finset.univ.image rightStep) := by
    rw [Finset.disjoint_left]
    intro s hsL hsR
    rcases Finset.mem_image.mp hsL with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hsR with ⟨b, _, hb⟩
    have h1 := (hleft_isU a).1.height_succ
    have h2 := (hright_isV b).1
    rw [← hb, h2] at h1
    omega
  have hunion : Finset.univ.image leftStep ∪ Finset.univ.image rightStep = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hleft_inj,
      Finset.card_image_of_injective _ hright_inj]
    simp only [Finset.card_univ, Fintype.card_fin, totalSteps_append]
  let term : Fin (totalSteps (Fin.append n m)) → ℝ := fun s ↦
    Real.log (chainIncrement (fun j ↦ F_W (mc.step j)) s /
      chainIncrement (fun j ↦ G_W (mc.step j)) s) *
      chainIncrement (fun j ↦ F_W (mc.step j)) s
  have hsplit : ∑ s : Fin (totalSteps (Fin.append n m)), term s =
      (∑ a : Fin (totalSteps n), term (leftStep a)) +
        (∑ b : Fin (totalSteps m), term (rightStep b)) := by
    rw [← hunion, Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h ↦ hleft_inj h),
      Finset.sum_image (fun _ _ _ _ h ↦ hright_inj h)]
  rw [relDivAlong_def, chainRelDiv_def, hsplit, neg_add_rev, add_comm]
  congr 1
  · rw [relDivAlong_def, chainRelDiv_def]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hsc_eq : leftProj (mc.step (leftStep a).castSucc) =
        (projLeftMaximalChain mc).step a.castSucc := by
      have hadj := (hleft_isU a).1
      have hsc_h : height (leftProj (mc.step (leftStep a).castSucc)) = (a : ℕ) := by
        have hh := hadj.height_succ
        rw [hleft_succ a, (hitLeftHeight_spec mc a.succ).1] at hh
        simp only [Fin.val_succ] at hh
        omega
      have hle1 : (hitLeftHeight mc a.castSucc : ℕ) ≤ ((leftStep a).castSucc : ℕ) :=
        (hitLeftHeight_spec mc a.castSucc).2 _ hsc_h
      have hle_pt : (projLeftMaximalChain mc).step a.castSucc ≤
          leftProj (mc.step (leftStep a).castSucc) := by
        have hw_le := mc.strictMono_step.monotone (Fin.le_iff_val_le_val.mpr hle1)
        intro r
        dsimp [projLeftMaximalChain, leftProj]
        exact hw_le (Fin.castAdd Q r)
      by_contra hne
      have hlt_h := height_strictMono (lt_of_le_of_ne hle_pt (Ne.symm hne))
      rw [(projLeftMaximalChain mc).height_step a.castSucc, hsc_h] at hlt_h
      exact lt_irrefl _ hlt_h
    have hss_eq : leftProj (mc.step (hitLeftHeight mc a.succ)) =
        (projLeftMaximalChain mc).step a.succ := rfl
    have hincF : chainIncrement (fun j ↦ F_W (mc.step j)) (leftStep a) =
        chainIncrement (fun j ↦ F_U ((projLeftMaximalChain mc).step j)) a := by
      rw [chainIncrement_apply, ← pairBundle_leftProj_rightProj (mc.step (leftStep a).succ),
        ← pairBundle_leftProj_rightProj (mc.step (leftStep a).castSucc),
        hF, hF, (hleft_isU a).2, hleft_succ a, hsc_eq, hss_eq, chainIncrement_apply]
      ring
    have hincG : chainIncrement (fun j ↦ G_W (mc.step j)) (leftStep a) =
        chainIncrement (fun j ↦ G_U ((projLeftMaximalChain mc).step j)) a := by
      rw [chainIncrement_apply, ← pairBundle_leftProj_rightProj (mc.step (leftStep a).succ),
        ← pairBundle_leftProj_rightProj (mc.step (leftStep a).castSucc),
        hG, hG, (hleft_isU a).2, hleft_succ a, hsc_eq, hss_eq, chainIncrement_apply]
      ring
    change Real.log (chainIncrement (fun j ↦ F_W (mc.step j)) (leftStep a) /
        chainIncrement (fun j ↦ G_W (mc.step j)) (leftStep a)) *
      chainIncrement (fun j ↦ F_W (mc.step j)) (leftStep a) = _
    rw [hincF, hincG]
  · rw [relDivAlong_def, chainRelDiv_def]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hsc_eq : rightProj (mc.step (rightStep b).castSucc) =
        (projRightMaximalChain mc).step b.castSucc := by
      have hadj := (hright_isV b).2
      have hsc_h : height (rightProj (mc.step (rightStep b).castSucc)) = (b : ℕ) := by
        have hh := hadj.height_succ
        rw [hright_succ b, (hitRightHeight_spec mc b.succ).1] at hh
        simp only [Fin.val_succ] at hh
        omega
      have hle1 : (hitRightHeight mc b.castSucc : ℕ) ≤ ((rightStep b).castSucc : ℕ) :=
        (hitRightHeight_spec mc b.castSucc).2 _ hsc_h
      have hle_pt : (projRightMaximalChain mc).step b.castSucc ≤
          rightProj (mc.step (rightStep b).castSucc) := by
        have hw_le := mc.strictMono_step.monotone (Fin.le_iff_val_le_val.mpr hle1)
        intro q
        dsimp [projRightMaximalChain, rightProj]
        exact hw_le (Fin.natAdd R q)
      by_contra hne
      have hlt_h := height_strictMono (lt_of_le_of_ne hle_pt (Ne.symm hne))
      rw [(projRightMaximalChain mc).height_step b.castSucc, hsc_h] at hlt_h
      exact lt_irrefl _ hlt_h
    have hss_eq : rightProj (mc.step (hitRightHeight mc b.succ)) =
        (projRightMaximalChain mc).step b.succ := rfl
    have hincF : chainIncrement (fun j ↦ F_W (mc.step j)) (rightStep b) =
        chainIncrement (fun j ↦ F_V ((projRightMaximalChain mc).step j)) b := by
      rw [chainIncrement_apply, ← pairBundle_leftProj_rightProj (mc.step (rightStep b).succ),
        ← pairBundle_leftProj_rightProj (mc.step (rightStep b).castSucc),
        hF, hF, (hright_isV b).1, hright_succ b, hsc_eq, hss_eq, chainIncrement_apply]
      ring
    have hincG : chainIncrement (fun j ↦ G_W (mc.step j)) (rightStep b) =
        chainIncrement (fun j ↦ G_V ((projRightMaximalChain mc).step j)) b := by
      rw [chainIncrement_apply, ← pairBundle_leftProj_rightProj (mc.step (rightStep b).succ),
        ← pairBundle_leftProj_rightProj (mc.step (rightStep b).castSucc),
        hG, hG, (hright_isV b).1, hright_succ b, hsc_eq, hss_eq, chainIncrement_apply]
      ring
    change Real.log (chainIncrement (fun j ↦ F_W (mc.step j)) (rightStep b) /
        chainIncrement (fun j ↦ G_W (mc.step j)) (rightStep b)) *
      chainIncrement (fun j ↦ F_W (mc.step j)) (rightStep b) = _
    rw [hincF, hincG]

/-! ### Proposition 1 and Corollary 1 -/

/-- **Proposition 1**: For additively separable functions
`F_W(u, v) = F_U(u) + F_V(v)` and `G_W(u, v) = G_U(u) + G_V(v)` on `W = U \times V`,
`\mathcal{D}(F_W \Vert G_W)\vert_W =`
`\mathcal{D}(F_U \Vert G_U)\vert_U + \mathcal{D}(F_V \Vert G_V)\vert_V`. -/
theorem bundleRelDiv_addSeparable {R Q : ℕ} {n : Fin R → ℕ} {m : Fin Q → ℕ}
    {F_W G_W : ChainBundle (Fin.append n m) → ℝ}
    {F_U G_U : ChainBundle n → ℝ} {F_V G_V : ChainBundle m → ℝ}
    (hF : IsAdditivelySeparable F_W F_U F_V) (hG : IsAdditivelySeparable G_W G_U G_V) :
    bundleRelDiv F_W G_W = bundleRelDiv F_U G_U + bundleRelDiv F_V G_V := by
  apply le_antisymm
  · obtain ⟨mcU, hmcU⟩ := exists_maximalChain_bundleRelDiv_eq F_U G_U
    obtain ⟨mcV, hmcV⟩ := exists_maximalChain_bundleRelDiv_eq F_V G_V
    calc
      bundleRelDiv F_W G_W ≤ relDivAlong (spliceMaximalChains mcU mcV) F_W G_W :=
        bundleRelDiv_le_relDivAlong _ F_W G_W
      _ = relDivAlong mcU F_U G_U + relDivAlong mcV F_V G_V :=
        relDivAlong_spliceMaximalChains hF hG mcU mcV
      _ = bundleRelDiv F_U G_U + bundleRelDiv F_V G_V := by rw [hmcU, hmcV]
  · obtain ⟨mc, hmc⟩ := exists_maximalChain_bundleRelDiv_eq F_W G_W
    rw [hmc, relDivAlong_addSeparable hF hG mc]
    exact add_le_add (bundleRelDiv_le_relDivAlong _ F_U G_U)
      (bundleRelDiv_le_relDivAlong _ F_V G_V)

end Papers.arxiv_2303_14261
