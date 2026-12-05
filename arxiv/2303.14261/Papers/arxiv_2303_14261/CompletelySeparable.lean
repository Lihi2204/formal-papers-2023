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

public import Papers.arxiv_2303_14261.AdditivelySeparable

/-!
# Completely Additively Separable Grading Functions on Chain Bundles

Formalizes Corollary 1 and the
decoupled and affine height-adjusted separable models in Section 5 of
Alexander Dukhovny, *Maximum Relative Divergence Principle for Grading Functions on Direct Products
of Chains* (`arXiv:2303.14261`).

## Main declarations

- `Papers.arxiv_2303_14261.bundleRelDiv_finOne`: agreement of single-chain bundle relative
  divergence (`R = 1`) with single-chain relative divergence.
- `Papers.arxiv_2303_14261.IsCompletelyAdditivelySeparable`: complete additive separability
  `F(\vec{w}) = \sum_{r=1}^R F_r(w_r)` (`main.tex` line 377).
- `Papers.arxiv_2303_14261.bundleRelDiv_completelyAdditivelySeparable` and
  `bundleRelDiv_completelyAdditivelySeparable_natural` (Corollary 1): decomposition across `R`
  component chains
  `\mathcal{D}(F \Vert G)\vert_W = \sum_{r=1}^R \mathcal{D}(F_r \Vert G_r)\vert_{X_r}`.
- `Papers.arxiv_2303_14261.completelyAddSeparable_decoupled_mrdp`: decoupled component-wise
  MRDP (`main.tex` line 399).
- `Papers.arxiv_2303_14261.bundleRelDiv_affineHeightAdjusted`: affine height-adjusted
  separable model `F(\vec{w}) = \sum_{r=1}^R F_r(w_r) + (a + b N(\vec{w}))` (`main.tex` lines
  401–407).

## Source correspondence

- Single-chain base case (`R = 1`): `bundleRelDiv_finOne`.
- Complete additive separability (`main.tex` line 377): `IsCompletelyAdditivelySeparable`,
  `strictMono_of_completelyAdditivelySeparable`.
- Corollary 1:
  `bundleRelDiv_completelyAdditivelySeparable`,
  `bundleRelDiv_completelyAdditivelySeparable_natural`.
- Decoupled MRDP and affine height-adjusted separable model (`main.tex` lines 399–407):
  `completelyAddSeparable_decoupled_mrdp`, `bundleRelDiv_affineHeightAdjusted`.

## Formalization Notes

- In Corollary 1 (`main.tex` line 394), the subscript on the right-hand side is printed as
  `\vert_{W_R}` instead of `\vert_{W_r}` (or `\vert_{X_r}`).
-/

public section

namespace Papers.arxiv_2303_14261

/-! ### Corollary 1 -/

/-- On a single chain (`R = 1`), bundle relative divergence agrees with single-chain relative
divergence. -/
theorem bundleRelDiv_finOne {n : Fin 1 → ℕ} (F G : ChainBundle n → ℝ) :
    bundleRelDiv F G =
      chainRelDiv (fun i : Fin (n 0 + 1) ↦ F fun r ↦ Fin.cast (by fin_cases r; rfl) i)
        (fun i : Fin (n 0 + 1) ↦ G fun r ↦ Fin.cast (by fin_cases r; rfl) i) := by
  have hL : totalSteps n = n 0 := by simp [totalSteps_def]
  have hmc_eq : ∀ mc : MaximalChain n,
      relDivAlong mc F G =
        chainRelDiv (fun i : Fin (n 0 + 1) ↦ F fun r ↦ Fin.cast (by fin_cases r; rfl) i)
          (fun i : Fin (n 0 + 1) ↦ G fun r ↦ Fin.cast (by fin_cases r; rfl) i) := by
    intro mc
    have hstep : ∀ k : Fin (totalSteps n + 1),
        mc.step k = fun r ↦ Fin.cast (by fin_cases r; rfl) (Fin.cast (congr_arg (· + 1) hL) k) := by
      intro k
      ext r
      fin_cases r
      have hh := mc.height_step k
      simp only [height_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hh
      simpa using hh
    rw [relDivAlong_def, chainRelDiv_def, chainRelDiv_def]
    congr 1
    refine Finset.sum_bij (fun k _ ↦ Fin.cast hL k) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congr_arg Fin.val h))
      (fun k _ ↦ ⟨Fin.cast hL.symm k, Finset.mem_univ _, by ext; simp⟩) (fun k _ ↦ ?_)
    have hc : mc.step k.castSucc =
        fun r ↦ Fin.cast (by fin_cases r; rfl) (Fin.cast hL k).castSucc := by
      rw [hstep]
      ext r
      fin_cases r
      rfl
    have hs : mc.step k.succ =
        fun r ↦ Fin.cast (by fin_cases r; rfl) (Fin.cast hL k).succ := by
      rw [hstep]
      ext r
      fin_cases r
      rfl
    simp only [chainIncrement_apply, hc, hs]
  obtain ⟨mc, hmc⟩ := exists_maximalChain_bundleRelDiv_eq F G
  rw [hmc, hmc_eq mc]

/-- A function `F : ChainBundle n → ℝ` is completely additively separable if
`F(\vec{w}) = \sum_{r=1}^R F_r(w_r)` (`main.tex` line 377). -/
def IsCompletelyAdditivelySeparable {R : ℕ} {n : Fin R → ℕ} (F : ChainBundle n → ℝ)
    (F_comp : ∀ r : Fin R, Fin (n r + 1) → ℝ) : Prop :=
  ∀ x : ChainBundle n, F x = ∑ r : Fin R, F_comp r (x r)

@[simp]
theorem isCompletelyAdditivelySeparable_iff {R : ℕ} {n : Fin R → ℕ} (F : ChainBundle n → ℝ)
    (F_comp : ∀ r : Fin R, Fin (n r + 1) → ℝ) :
    IsCompletelyAdditivelySeparable F F_comp ↔
      ∀ x : ChainBundle n, F x = ∑ r : Fin R, F_comp r (x r) :=
  Iff.rfl

theorem strictMono_of_completelyAdditivelySeparable {R : ℕ} {n : Fin R → ℕ}
    {F : ChainBundle n → ℝ} {F_comp : ∀ r : Fin R, Fin (n r + 1) → ℝ}
    (hsep : IsCompletelyAdditivelySeparable F F_comp) (hcomp : ∀ r : Fin R, StrictMono (F_comp r)) :
    StrictMono F := by
  intro x y hxy
  rw [hsep x, hsep y]
  rw [Pi.lt_def] at hxy
  obtain ⟨hle, r₀, hlt⟩ := hxy
  exact Finset.sum_lt_sum (fun r _ ↦ (hcomp r).monotone (hle r))
    ⟨r₀, Finset.mem_univ r₀, hcomp r₀ hlt⟩

/-- **Corollary 1**: For completely additively separable functions
`F(\vec{w}) = \sum_{r=1}^R F_r(w_r)` and `G(\vec{w}) = \sum_{r=1}^R G_r(w_r)`,
`\mathcal{D}(F \Vert G)\vert_W = \sum_{r=1}^R \mathcal{D}(F_r \Vert G_r)\vert_{X_r}`. -/
theorem bundleRelDiv_completelyAdditivelySeparable {R : ℕ} {n : Fin R → ℕ}
    {F G : ChainBundle n → ℝ}
    {F_comp G_comp : ∀ r : Fin R, Fin (n r + 1) → ℝ}
    (hF : IsCompletelyAdditivelySeparable F F_comp)
    (hG : IsCompletelyAdditivelySeparable G G_comp) :
    bundleRelDiv F G = ∑ r : Fin R, chainRelDiv (F_comp r) (G_comp r) := by
  induction R with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    obtain ⟨mc, hmc⟩ := exists_maximalChain_bundleRelDiv_eq F G
    rw [hmc, relDivAlong_def, chainRelDiv_def]
    simp
  | succ R ih =>
    let F_app : ChainBundle (Fin.append (fun _ : Fin 1 ↦ n 0) (Fin.tail n)) → ℝ := fun w ↦
      F_comp 0 (leftProj w 0) + ∑ i : Fin R, F_comp i.succ (rightProj w i)
    let G_app : ChainBundle (Fin.append (fun _ : Fin 1 ↦ n 0) (Fin.tail n)) → ℝ := fun w ↦
      G_comp 0 (leftProj w 0) + ∑ i : Fin R, G_comp i.succ (rightProj w i)
    have hsepF : IsAdditivelySeparable F_app
        (fun u : ChainBundle (fun _ : Fin 1 ↦ n 0) ↦ F_comp 0 (u 0))
        (fun v : ChainBundle (Fin.tail n) ↦ ∑ i : Fin R, F_comp i.succ (v i)) := by
      intro u v
      simp only [F_app, leftProj_pairBundle, rightProj_pairBundle]
    have hsepG : IsAdditivelySeparable G_app
        (fun u : ChainBundle (fun _ : Fin 1 ↦ n 0) ↦ G_comp 0 (u 0))
        (fun v : ChainBundle (Fin.tail n) ↦ ∑ i : Fin R, G_comp i.succ (v i)) := by
      intro u v
      simp only [G_app, leftProj_pairBundle, rightProj_pairBundle]
    have hbridge : bundleRelDiv F G = bundleRelDiv F_app G_app := by
      let castW : ChainBundle (Fin.append (fun _ : Fin 1 ↦ n 0) (Fin.tail n)) → ChainBundle n :=
        fun w r ↦
          if hr : (r : ℕ) = 0 then
            Fin.cast (by
              have hr0 : r = 0 := Fin.ext hr
              subst hr0
              rfl) (leftProj w 0)
          else
            Fin.cast (by
              have hlt : (r : ℕ) - 1 < R := by
                have := r.2
                omega
              have hr_eq : r = Fin.succ ⟨(r : ℕ) - 1, hlt⟩ := by
                ext
                simp only [Fin.val_succ]
                omega
              conv_rhs => rw [hr_eq]
              rfl) (rightProj w ⟨(r : ℕ) - 1, by
                have := r.2
                omega⟩)
      let uncastW : ChainBundle n → ChainBundle (Fin.append (fun _ : Fin 1 ↦ n 0) (Fin.tail n)) :=
        fun x idx ↦ Fin.addCases (motive := fun i ↦
          Fin (Fin.append (fun _ : Fin 1 ↦ n 0) (Fin.tail n) i + 1))
          (fun _ ↦ Fin.cast (by simp) (x 0))
          (fun i ↦ Fin.cast (by simp [Fin.tail]) (x i.succ)) idx
      have hcast_uncast : ∀ x : ChainBundle n, castW (uncastW x) = x := by
        intro x
        ext r
        cases r using Fin.cases with
        | zero => simp [castW, uncastW]
        | succ i =>
          simp only [castW, uncastW, rightProj_apply, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte,
            Fin.val_cast, Fin.addCases_right]
          congr 2
      have huncast_cast :
          ∀ w : ChainBundle (Fin.append (fun _ : Fin 1 ↦ n 0) (Fin.tail n)),
            uncastW (castW w) = w := by
        intro w
        ext idx
        cases idx using Fin.addCases with
        | left z =>
          have hz : z = 0 := Subsingleton.elim _ _
          subst hz
          simp [uncastW, castW]
        | right i =>
          simp [uncastW, castW]
          rfl
      have hF_pull : ∀ w, F (castW w) = F_app w := by
        intro w
        rw [hF, Fin.sum_univ_succ]
        simp [F_app, castW]
        rfl
      have hG_pull : ∀ w, G (castW w) = G_app w := by
        intro w
        rw [hG, Fin.sum_univ_succ]
        simp [G_app, castW]
        rfl
      have hadj_cast : ∀ {w₁ w₂}, IsAdjacent w₁ w₂ → IsAdjacent (castW w₁) (castW w₂) := by
        intro w₁ w₂ ⟨idx₀, hval, hrest⟩
        cases idx₀ using Fin.addCases with
        | left z₀ =>
          have hz0 : z₀ = 0 := Subsingleton.elim _ _
          subst hz0
          refine ⟨0, ?_, fun r hr ↦ ?_⟩
          · simp only [castW, Fin.val_zero, ↓reduceDIte, leftProj_apply, Fin.val_cast]
            exact hval
          · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hr
            ext
            simp only [castW, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, rightProj_apply,
              Fin.val_cast]
            refine congr_arg Fin.val (hrest (Fin.natAdd 1 i) fun h ↦ ?_)
            have hv := congr_arg Fin.val h
            simp at hv
        | right i₀ =>
          refine ⟨i₀.succ, ?_, fun r hr ↦ ?_⟩
          · simp only [castW, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, rightProj_apply,
              Fin.val_cast]
            exact hval
          · cases r using Fin.cases with
            | zero =>
              ext
              simp only [castW, Fin.val_zero, ↓reduceDIte, leftProj_apply, Fin.val_cast]
              refine congr_arg Fin.val (hrest (Fin.castAdd R 0) fun h ↦ ?_)
              have hv := congr_arg Fin.val h
              simp at hv
              omega
            | succ i =>
              have hi_ne : i ≠ i₀ := fun h ↦ hr (congr_arg Fin.succ h)
              ext
              simp only [castW, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, rightProj_apply,
                Fin.val_cast]
              refine congr_arg Fin.val (hrest (Fin.natAdd 1 i) fun h ↦ hi_ne ?_)
              have hv := congr_arg Fin.val h
              simp only [Fin.val_natAdd] at hv
              exact Fin.ext (by omega)
      have hadj_uncast : ∀ {x₁ x₂}, IsAdjacent x₁ x₂ → IsAdjacent (uncastW x₁) (uncastW x₂) := by
        intro x₁ x₂ ⟨r₀, hval, hrest⟩
        cases r₀ using Fin.cases with
        | zero =>
          refine ⟨Fin.castAdd R 0, ?_, fun idx hidx ↦ ?_⟩
          · simp only [uncastW, Fin.addCases_left, Fin.val_cast]
            exact hval
          · cases idx using Fin.addCases with
            | left z =>
              have hz : z = 0 := Subsingleton.elim _ _
              subst hz
              exact absurd rfl hidx
            | right i =>
              ext
              simp only [uncastW, Fin.addCases_right, Fin.val_cast]
              exact congr_arg Fin.val (hrest i.succ (Fin.succ_ne_zero i))
        | succ i₀ =>
          refine ⟨Fin.natAdd 1 i₀, ?_, fun idx hidx ↦ ?_⟩
          · simp only [uncastW, Fin.addCases_right, Fin.val_cast]
            exact hval
          · cases idx using Fin.addCases with
            | left z =>
              have hz : z = 0 := Subsingleton.elim _ _
              subst hz
              ext
              simp only [uncastW, Fin.addCases_left, Fin.val_cast]
              exact congr_arg Fin.val (hrest 0 (Fin.succ_ne_zero i₀).symm)
            | right i =>
              have hi_ne : i ≠ i₀ := fun h ↦ hidx (congr_arg (Fin.natAdd 1) h)
              ext
              simp only [uncastW, Fin.addCases_right, Fin.val_cast]
              exact congr_arg Fin.val (hrest i.succ fun h ↦ hi_ne (Fin.succ_inj.mp h))
      have hlen_eq : totalSteps (Fin.append (fun _ : Fin 1 ↦ n 0) (Fin.tail n)) = totalSteps n := by
        rw [totalSteps_append]
        simp only [totalSteps_def, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, Fin.sum_univ_succ, Fin.tail_def]
      have hlen_succ :
          totalSteps n + 1 = totalSteps (Fin.append (fun _ : Fin 1 ↦ n 0) (Fin.tail n)) + 1 :=
        congr_arg (· + 1) hlen_eq.symm
      apply le_antisymm
      · obtain ⟨mc, hmc⟩ := exists_maximalChain_bundleRelDiv_eq F_app G_app
        let mc' : MaximalChain n :=
          { step := fun k ↦ castW (mc.step (Fin.cast hlen_succ k))
            step_zero := by
              have h0 : Fin.cast hlen_succ (0 : Fin (totalSteps n + 1)) = 0 := rfl
              rw [h0, mc.step_zero]
              ext r
              cases r using Fin.cases <;> simp [castW] <;> rfl
            step_last := by
              have hlast : Fin.cast hlen_succ (Fin.last (totalSteps n)) =
                  Fin.last (totalSteps (Fin.append (fun _ : Fin 1 ↦ n 0) (Fin.tail n))) := by
                ext
                simp [hlen_eq]
              rw [hlast, mc.step_last]
              ext r
              cases r using Fin.cases <;> simp [castW]
            step_adj := fun k ↦ hadj_cast (mc.step_adj (Fin.cast hlen_eq.symm k)) }
        calc
          bundleRelDiv F G ≤ relDivAlong mc' F G := bundleRelDiv_le_relDivAlong mc' F G
          _ = relDivAlong mc F_app G_app := by
            rw [relDivAlong_def, chainRelDiv_def, relDivAlong_def, chainRelDiv_def]
            congr 1
            refine Finset.sum_bij (fun k _ ↦ Fin.cast hlen_eq.symm k)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h))
              (fun k _ ↦ ⟨Fin.cast hlen_eq k, Finset.mem_univ _, by ext; simp⟩) (fun k _ ↦ ?_)
            dsimp [mc']
            simp only [hF_pull, hG_pull]
          _ = bundleRelDiv F_app G_app := hmc.symm
      · obtain ⟨mc, hmc⟩ := exists_maximalChain_bundleRelDiv_eq F G
        let mc' : MaximalChain (Fin.append (fun _ : Fin 1 ↦ n 0) (Fin.tail n)) :=
          { step := fun k ↦ uncastW (mc.step (Fin.cast hlen_succ.symm k))
            step_zero := by
              have h0 :
                  Fin.cast hlen_succ.symm
                    (0 : Fin (totalSteps (Fin.append (fun _ : Fin 1 ↦ n 0) (Fin.tail n)) + 1)) =
                  0 :=
                rfl
              rw [h0, mc.step_zero]
              ext idx
              cases idx using Fin.addCases <;> simp [uncastW] <;> rfl
            step_last := by
              have hlast :
                  Fin.cast hlen_succ.symm
                    (Fin.last (totalSteps (Fin.append (fun _ : Fin 1 ↦ n 0) (Fin.tail n)))) =
                  Fin.last (totalSteps n) := by
                ext
                simp
              rw [hlast, mc.step_last]
              ext idx
              cases idx using Fin.addCases with
              | left z =>
                have hz : z = 0 := Subsingleton.elim _ _
                subst hz
                simp [uncastW]
              | right i =>
                simp [uncastW]
            step_adj := fun k ↦ hadj_uncast (mc.step_adj (Fin.cast hlen_eq k)) }
        calc
          bundleRelDiv F_app G_app ≤ relDivAlong mc' F_app G_app :=
            bundleRelDiv_le_relDivAlong mc' F_app G_app
          _ = relDivAlong mc F G := by
            rw [relDivAlong_def, chainRelDiv_def, relDivAlong_def, chainRelDiv_def]
            congr 1
            refine Finset.sum_bij (fun k _ ↦ Fin.cast hlen_eq k)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h))
              (fun k _ ↦ ⟨Fin.cast hlen_eq.symm k, Finset.mem_univ _, by ext; simp⟩) (fun k _ ↦ ?_)
            dsimp [mc']
            simp only [← hF_pull, ← hG_pull, hcast_uncast]
          _ = bundleRelDiv F G := hmc.symm
    have htail_eq :
        bundleRelDiv (fun v : ChainBundle (Fin.tail n) ↦ ∑ i : Fin R, F_comp i.succ (v i))
          (fun v : ChainBundle (Fin.tail n) ↦ ∑ i : Fin R, G_comp i.succ (v i)) =
        ∑ i : Fin R, chainRelDiv (F_comp i.succ) (G_comp i.succ) :=
      ih (n := Fin.tail n) (F_comp := fun i ↦ F_comp i.succ) (G_comp := fun i ↦ G_comp i.succ)
        (fun _ ↦ rfl) (fun _ ↦ rfl)
    rw [hbridge, bundleRelDiv_addSeparable hsepF hsepG, htail_eq,
      bundleRelDiv_finOne, Fin.sum_univ_succ]
    simp

/-- **Corollary 1 (`\label{MRDP all +separable}`, line 393)**: For completely additively
separable `F(\vec{w}) = \sum_{r=1}^R F_r(w_r)`,
`\mathcal{D}(F \Vert N)\vert_W = \sum_{r=1}^R \mathcal{D}(F_r \Vert N_r)\vert_{X_r}`. -/
theorem bundleRelDiv_completelyAdditivelySeparable_natural {R : ℕ} {n : Fin R → ℕ}
    {F : ChainBundle n → ℝ} {F_comp : ∀ r : Fin R, Fin (n r + 1) → ℝ}
    (hF : IsCompletelyAdditivelySeparable F F_comp) :
    bundleRelDiv F naturalGF = ∑ r : Fin R, chainRelDiv (F_comp r) (ordinalGF (n r)) := by
  have hN : IsCompletelyAdditivelySeparable (naturalGF (n := n)) (fun r ↦ ordinalGF (n r)) := by
    intro x
    simp [naturalGF_apply, height_def, ordinalGF_apply]
  exact bundleRelDiv_completelyAdditivelySeparable hF hN

/-- **Decoupled component-wise MRDP (`main.tex` line 399)**: When the constraints on
`F(\vec{w}) = \sum_{r=1}^R F_r(w_r)` decouple into separate constraints `P_r(F_r)` on each chain,
maximizing `\mathcal{D}(F \Vert N)\vert_W` reduces to maximizing
`\mathcal{D}(F_r \Vert N_r)\vert_{X_r}` independently for each `r`. -/
theorem completelyAddSeparable_decoupled_mrdp {R : ℕ} {n : Fin R → ℕ}
    (P : ∀ r : Fin R, (Fin (n r + 1) → ℝ) → Prop)
    (F_star_comp : ∀ r : Fin R, Fin (n r + 1) → ℝ)
    (hopt : ∀ (r : Fin R) (g : Fin (n r + 1) → ℝ),
      P r g → chainRelDiv g (ordinalGF (n r)) ≤ chainRelDiv (F_star_comp r) (ordinalGF (n r)))
    (F : ChainBundle n → ℝ) (F_comp : ∀ r : Fin R, Fin (n r + 1) → ℝ)
    (hF : IsCompletelyAdditivelySeparable F F_comp) (hP : ∀ r : Fin R, P r (F_comp r)) :
    bundleRelDiv F naturalGF ≤
      bundleRelDiv (fun x : ChainBundle n ↦ ∑ r : Fin R, F_star_comp r (x r)) naturalGF := by
  rw [bundleRelDiv_completelyAdditivelySeparable_natural hF,
    bundleRelDiv_completelyAdditivelySeparable_natural (fun _ ↦ rfl)]
  exact Finset.sum_le_sum fun r _ ↦ hopt r (F_comp r) (hP r)

/-- **Affine height-adjusted separable model (`main.tex` lines 401–407)**: Adding an affine
height-dependent cost `a + b N(\vec{w})` (`b > 0`) to a completely additively separable
function `F(\vec{w}) = \sum_{r=1}^R F_r(w_r)` yields
`\mathcal{D}(F + a + b N \Vert N)\vert_W =`
`\sum_{r=1}^R \mathcal{D}(F_r + b N_r \Vert N_r)\vert_{X_r}`. -/
theorem bundleRelDiv_affineHeightAdjusted {R : ℕ} {n : Fin R → ℕ}
    (F_comp : ∀ r : Fin R, Fin (n r + 1) → ℝ) (a b : ℝ) :
    bundleRelDiv (fun x : ChainBundle n ↦ (∑ r : Fin R, F_comp r (x r)) + (a + b * naturalGF x))
      naturalGF =
      ∑ r : Fin R,
        chainRelDiv (fun i ↦ F_comp r i + b * ordinalGF (n r) i) (ordinalGF (n r)) := by
  have hshift :
      bundleRelDiv (fun x : ChainBundle n ↦ a + ((∑ r : Fin R, F_comp r (x r)) + b * naturalGF x))
        (fun x : ChainBundle n ↦ 0 + naturalGF x) =
      bundleRelDiv (fun x : ChainBundle n ↦ (∑ r : Fin R, F_comp r (x r)) + b * naturalGF x)
        naturalGF :=
    bundleRelDiv_add_const a 0 _ _
  have hfn :
      (fun x : ChainBundle n ↦ (∑ r : Fin R, F_comp r (x r)) + (a + b * naturalGF x)) =
      fun x : ChainBundle n ↦ a + ((∑ r : Fin R, F_comp r (x r)) + b * naturalGF x) := by
    ext x
    ring
  simp only [zero_add] at hshift
  rw [hfn, hshift]
  refine bundleRelDiv_completelyAdditivelySeparable_natural fun x ↦ ?_
  simp only [naturalGF_apply, height_def, ordinalGF_apply, Nat.cast_sum, Finset.mul_sum,
    Finset.sum_add_distrib]

end Papers.arxiv_2303_14261
