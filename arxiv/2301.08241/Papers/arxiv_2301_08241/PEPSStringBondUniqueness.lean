module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Jia, Angela Capel, "A generic quantum
   Wielandt's inequality", arXiv:2301.08241 (v3), https://arxiv.org/abs/2301.08241, DOI:
   https://doi.org/10.22331/q-2024-05-02-1331. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08241.MPS
public import Papers.arxiv_2301_08241.PEPSParentHamiltonian

/-!
# Deterministic 2D String-Bond PEPS Parent Hamiltonian Uniqueness

This module proves deterministic ground-state uniqueness on the periodic 2D torus
`ZMod M₁ × ZMod M₂` for 2D string-bond PEPS tensors `A₀ = stringBondTensor2D B B` at patch
scale `L₀ + 1` whenever `1 ≤ n`, `1 ≤ L₀`, `L₀ + 1 ≤ M₁`, `L₀ + 1 ≤ M₂`, `d ^ 2 ≤ g`, and
`wordSpan B L₀ = ⊤` (the base-point uniqueness step used in the proof of **Theorem 2**,
`cor:generic_L_PEPS`, in Yifan Jia and Ángela Capel, *A generic quantum Wielandt's inequality*,
`arXiv:2301.08241v3`):

- `ringContraction_eq_trace_wordProd`, `pepsZModTorusVec2D_stringBond_active`,
  `pepsZModTorusVec2D_stringBond_of_not_lt`: torus contraction factorization and vanishing on
  inactive physical labels.
- `stringBond_unique_ground_state`: `pepsZModTorusVec2D A₀ ≠ 0` and
  `LinearMap.ker (pepsParentHamiltonian2D (L := L₀ + 1) A₀) =
    Submodule.span ℂ {pepsZModTorusVec2D A₀}`, proved by sweeping row-by-row and column-by-column
  via the 1D MPS parent Hamiltonian uniqueness theorem (`mps_unique_ground_state_of_injective`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_08241

section TorusStringBond

/-- Periodic 1D ring contraction of `M` matrices `B (w j)` on `ZMod M` equals the trace of the
ordered product `wordProd B (fun j : Fin M ↦ w (j.1 : ZMod M))`. -/
private lemma ringContraction_eq_trace_wordProd {d n M : ℕ} [NeZero M]
    (B : Fin d → Matrix (Fin n) (Fin n) ℂ) (w : ZMod M → Fin d) :
    (∑ f : ZMod M → Fin n, ∏ j : ZMod M, B (w j) (f j) (f (j + 1))) =
      (wordProd B (fun j : Fin M ↦ w (j.1 : ZMod M))).trace := by
  classical
  have hM : 0 < M := NeZero.pos M
  let eIdx : Fin M ≃ ZMod M :=
    { toFun := fun j ↦ (j.1 : ZMod M)
      invFun := fun z ↦ ⟨z.val, ZMod.val_lt z⟩
      left_inv := fun j ↦ Fin.ext (ZMod.val_natCast_of_lt j.2)
      right_inv := fun z ↦ ZMod.natCast_zmod_val z }
  rw [← Equiv.sum_comp (Equiv.piCongrLeft (fun _ ↦ Fin n) eIdx)]
  have hprod : ∀ f : Fin M → Fin n,
      (∏ j : ZMod M, B (w j)
        ((Equiv.piCongrLeft (fun _ ↦ Fin n) eIdx f) j)
        ((Equiv.piCongrLeft (fun _ ↦ Fin n) eIdx f) (j + 1))) =
      ∏ j : Fin M, B (w (j.1 : ZMod M)) (f j) (f ⟨(j.1 + 1) % M, Nat.mod_lt _ hM⟩) := by
    intro f
    rw [← Equiv.prod_comp eIdx]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have h1 : (Equiv.piCongrLeft (fun _ ↦ Fin n) eIdx f) (eIdx j) = f j :=
      Equiv.piCongrLeft_apply_apply (fun _ ↦ Fin n) eIdx f j
    have h2 : (Equiv.piCongrLeft (fun _ ↦ Fin n) eIdx f) (eIdx j + 1) =
        f ⟨(j.1 + 1) % M, Nat.mod_lt _ hM⟩ := by
      have heq : eIdx j + 1 = eIdx ⟨(j.1 + 1) % M, Nat.mod_lt _ hM⟩ := by
        dsimp [eIdx]
        rw [← Nat.cast_one, ← Nat.cast_add, ZMod.natCast_mod]
      rw [heq]
      exact Equiv.piCongrLeft_apply_apply (fun _ ↦ Fin n) eIdx f _
    rw [h1, h2]
    rfl
  simp_rw [hprod]
  let eClose : (Fin M → Fin n) ≃
      {p : Fin n × (Fin (M + 1) → Fin n) // p.2 0 = p.1 ∧ p.2 (Fin.last M) = p.1} :=
    { toFun := fun f ↦
        ⟨(f ⟨0, hM⟩, fun t : Fin (M + 1) ↦ f ⟨t.1 % M, Nat.mod_lt _ hM⟩),
          ⟨by simp [Nat.mod_eq_of_lt hM], by simp⟩⟩
      invFun := fun q j ↦ q.1.2 j.castSucc
      left_inv := fun f ↦ funext fun j ↦ by simp [Nat.mod_eq_of_lt j.2]
      right_inv := fun ⟨⟨u, g⟩, hg0, hgM⟩ ↦ Subtype.ext (Prod.ext
        (by dsimp at hg0 ⊢; exact hg0)
        (funext fun t ↦ by
          dsimp at hg0 hgM ⊢
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ t.2) with hlt | heq
          · exact congr_arg g (Fin.ext (Nat.mod_eq_of_lt hlt))
          · have h0 : (⟨t.1 % M, Nat.lt_succ_of_lt (Nat.mod_lt _ hM)⟩ : Fin (M + 1)) = 0 :=
              Fin.ext (by simp [heq])
            have hlast : t = Fin.last M := Fin.ext heq
            rw [h0, hlast, hg0, hgM])) }
  rw [← Equiv.sum_comp eClose.symm]
  have hsum_sub :
      (∑ q : {p : Fin n × (Fin (M + 1) → Fin n) // p.2 0 = p.1 ∧ p.2 (Fin.last M) = p.1},
        ∏ j : Fin M, B (w (j.1 : ZMod M))
          (eClose.symm q j) (eClose.symm q ⟨(j.1 + 1) % M, Nat.mod_lt _ hM⟩)) =
      ∑ u : Fin n, ∑ g : Fin (M + 1) → Fin n,
        if g 0 = u ∧ g (Fin.last M) = u then
          ∏ t : Fin M, B (w (t.1 : ZMod M)) (g t.castSucc) (g t.succ)
        else 0 := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    have hsub := Finset.sum_subtype (F := Subtype.fintype _)
      (Finset.univ.filter (fun p : Fin n × (Fin (M + 1) → Fin n) ↦
        p.2 0 = p.1 ∧ p.2 (Fin.last M) = p.1))
      (fun _ ↦ Finset.mem_filter_univ _)
      (fun p : Fin n × (Fin (M + 1) → Fin n) ↦
        ∏ t : Fin M, B (w (t.1 : ZMod M)) (p.2 t.castSucc) (p.2 t.succ))
    rw [hsub]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have heClose_symm : ∀ (q' : {p : Fin n × (Fin (M + 1) → Fin n) //
        p.2 0 = p.1 ∧ p.2 (Fin.last M) = p.1}) (i : Fin M),
        eClose.symm q' i = q'.1.2 i.castSucc := fun _ _ ↦ rfl
    rw [heClose_symm, heClose_symm]
    congr 1
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt j.2) with hlt | heq
    · have hm : (j.1 + 1) % M = j.1 + 1 := Nat.mod_eq_of_lt hlt
      have hfin : (⟨(j.1 + 1) % M, Nat.mod_lt _ hM⟩ : Fin M).castSucc = j.succ :=
        Fin.ext hm
      rw [hfin]
    · have hm : (j.1 + 1) % M = 0 := by
        change (j.1).succ % M = 0
        rw [heq, Nat.mod_self]
      have hfin0 : (⟨(j.1 + 1) % M, Nat.mod_lt _ hM⟩ : Fin M).castSucc = 0 :=
        Fin.ext hm
      have hlast : j.succ = Fin.last M := Fin.ext heq
      rw [hfin0, hlast, q.2.1, q.2.2]
  rw [hsum_sub, Matrix.trace]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  exact lineContraction_eq_wordProd B (fun j : Fin M ↦ w (j.1 : ZMod M)) u u

/-- On any torus configuration `σ` having a site with `d ^ 2 ≤ (σ z).1`, the string-bond PEPS
torus state vanishes. -/
private lemma pepsZModTorusVec2D_stringBond_of_not_lt {g n d M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    (B_v B_h : Fin d → Matrix (Fin n) (Fin n) ℂ)
    {σ : ZMod M₁ × ZMod M₂ → Fin g} (hz : ∃ z : ZMod M₁ × ZMod M₂, d ^ 2 ≤ (σ z).1) :
    (pepsZModTorusVec2D (M₁ := M₁) (M₂ := M₂) (stringBondTensor2D B_v B_h)).ofLp σ = 0 := by
  rcases hz with ⟨z, hzd⟩
  rw [pepsZModTorusVec2D_apply]
  refine Finset.sum_eq_zero fun h _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
  refine Finset.prod_eq_zero (Finset.mem_univ z.1) ?_
  refine Finset.prod_eq_zero (Finset.mem_univ z.2) ?_
  rw [stringBondTensor2D_apply]
  exact dite_eq_right (not_lt.mpr hzd)

/-- Exact torus factorization of `pepsZModTorusVec2D (stringBondTensor2D B_v B_h)` on active
configurations `∀ z, (σ z).1 < d ^ 2`. -/
private lemma pepsZModTorusVec2D_stringBond_active {g n d M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    (B_v B_h : Fin d → Matrix (Fin n) (Fin n) ℂ)
    {σ : ZMod M₁ × ZMod M₂ → Fin g} (hact : ∀ z : ZMod M₁ × ZMod M₂, (σ z).1 < d ^ 2) :
    (pepsZModTorusVec2D (M₁ := M₁) (M₂ := M₂) (stringBondTensor2D B_v B_h)).ofLp σ =
      (∏ i : ZMod M₁, (wordProd B_h (fun j : Fin M₂ ↦
        (⟨(σ (i, (j.1 : ZMod M₂))).1 % d,
          Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hact)⟩ : Fin d))).trace) *
      (∏ j : ZMod M₂, (wordProd B_v (fun i : Fin M₁ ↦
        (⟨(σ ((i.1 : ZMod M₁), j)).1 / d,
          (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hact)).mpr
            (by simpa [sq] using hact _)⟩ : Fin d))).trace) := by
  have hd0 : 0 < d := by
    have h0 := hact (0, 0)
    exact Nat.pos_of_ne_zero fun hd ↦ by simp [hd] at h0
  let w_v : ZMod M₁ × ZMod M₂ → Fin d := fun z ↦
    ⟨(σ z).1 / d, (Nat.div_lt_iff_lt_mul hd0).mpr (by simpa [sq] using hact z)⟩
  let w_h : ZMod M₁ × ZMod M₂ → Fin d := fun z ↦ ⟨(σ z).1 % d, Nat.mod_lt _ hd0⟩
  have hcoeff : ∀ (i : ZMod M₁) (j : ZMod M₂) (l r u d' : Fin n),
      (stringBondTensor2D (g := g) B_v B_h).coeff (σ (i, j)) l r u d' =
        B_h (w_h (i, j)) l r * B_v (w_v (i, j)) u d' := by
    intro i j l r u d'
    rw [stringBondTensor2D_apply]
    exact dite_eq_left (hact (i, j))
  rw [pepsZModTorusVec2D_apply]
  simp_rw [hcoeff, Finset.prod_mul_distrib, ← Fintype.sum_mul_sum]
  congr 1
  · rw [← Equiv.sum_comp (Equiv.curry (ZMod M₁) (ZMod M₂) (Fin n)).symm]
    refine (Fintype.prod_sum fun (i : ZMod M₁) (row : ZMod M₂ → Fin n) ↦
      ∏ j : ZMod M₂, B_h (w_h (i, j)) (row j) (row (j + 1))).symm.trans ?_
    exact Finset.prod_congr rfl fun i _ ↦
      ringContraction_eq_trace_wordProd B_h (fun j : ZMod M₂ ↦ w_h (i, j))
  · have hswap :
        (∑ f : ZMod M₁ × ZMod M₂ → Fin n,
          ∏ i : ZMod M₁, ∏ j : ZMod M₂, B_v (w_v (i, j)) (f (i, j)) (f (i + 1, j))) =
        ∑ col : ZMod M₂ → ZMod M₁ → Fin n,
          ∏ j : ZMod M₂, ∏ i : ZMod M₁, B_v (w_v (i, j)) (col j i) (col j (i + 1)) := by
      let eSwap := (Equiv.curry (ZMod M₂) (ZMod M₁) (Fin n)).symm.trans
        (Equiv.piCongrLeft (fun _ ↦ Fin n) (Equiv.prodComm (ZMod M₂) (ZMod M₁)))
      rw [← Equiv.sum_comp eSwap]
      refine Finset.sum_congr rfl fun col _ ↦ ?_
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
      have happ : ∀ x y, eSwap col (x, y) = col y x := fun x y ↦ by
        simp [eSwap, Equiv.piCongrLeft_apply]
      rw [happ, happ]
    rw [hswap]
    refine (Fintype.prod_sum fun (j : ZMod M₂) (col : ZMod M₁ → Fin n) ↦
      ∏ i : ZMod M₁, B_v (w_v (i, j)) (col i) (col (i + 1))).symm.trans ?_
    exact Finset.prod_congr rfl fun j _ ↦
      ringContraction_eq_trace_wordProd B_v (fun i : ZMod M₁ ↦ w_v (i, j))

/-- If `wordSpan B L₀ = ⊤` (`1 ≤ n`, `1 ≤ L₀`, `L₀ ≤ M`), there exists a length-`M` word `u`
with `(wordProd B u).trace ≠ 0`. -/
private lemma exists_wordProd_trace_ne_zero_of_wordSpan_eq_top {d n L₀ M : ℕ}
    (hn : 1 ≤ n) (hL₀ : 1 ≤ L₀) (hM : L₀ ≤ M)
    {B : Fin d → Matrix (Fin n) (Fin n) ℂ} (hB : wordSpan B L₀ = ⊤) :
    ∃ u : Fin M → Fin d, (wordProd B u).trace ≠ 0 := by
  by_contra hall
  push Not at hall
  have htopM : wordSpan B M = ⊤ := wordSpan_eq_top_of_ge hL₀ hB hM
  have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ wordSpan B M := htopM ▸ Submodule.mem_top
  rw [wordSpan_def] at h1
  have htr0 : (1 : Matrix (Fin n) (Fin n) ℂ).trace = 0 :=
    Submodule.span_induction (p := fun Z _ ↦ Z.trace = 0)
      (fun _ hw ↦ by rcases hw with ⟨u, rfl⟩; exact hall u) (by simp)
      (fun _ _ _ _ iha ihb ↦ by rw [Matrix.trace_add, iha, ihb, add_zero])
      (fun c _ _ ih ↦ by rw [Matrix.trace_smul, ih, smul_zero]) h1
  rw [Matrix.trace_one, Fintype.card_fin, Nat.cast_eq_zero] at htr0
  omega

end TorusStringBond

section StringBondUniqueness

private def packGrid2D {g d : ℕ} (hd : d ^ 2 ≤ g) (iv ih : Fin d) : Fin g :=
  ⟨iv.1 * d + ih.1, by
    have h1 : iv.1 * d + ih.1 < d ^ 2 := by
      have hv : iv.1 + 1 ≤ d := iv.2
      have hh : ih.1 < d := ih.2
      nlinarith [sq d]
    exact lt_of_lt_of_le h1 hd⟩

private lemma packGrid2D_lt {g d : ℕ} (hd : d ^ 2 ≤ g) (iv ih : Fin d) :
    (packGrid2D hd iv ih).1 < d ^ 2 := by
  dsimp [packGrid2D]
  have hv : iv.1 + 1 ≤ d := iv.2
  have hh : ih.1 < d := ih.2
  nlinarith [sq d]

private lemma packGrid2D_div {g d : ℕ} (hd : d ^ 2 ≤ g) (hd0 : 0 < d) (iv ih : Fin d) :
    (⟨(packGrid2D hd iv ih).1 / d,
      (Nat.div_lt_iff_lt_mul hd0).mpr (by simpa [sq] using packGrid2D_lt hd iv ih)⟩ : Fin d) =
      iv := by
  ext; dsimp [packGrid2D]
  rw [mul_comm iv.1 d, Nat.mul_add_div hd0, Nat.div_eq_of_lt ih.2, add_zero]

private lemma packGrid2D_mod {g d : ℕ} (hd : d ^ 2 ≤ g) (hd0 : 0 < d) (iv ih : Fin d) :
    (⟨(packGrid2D hd iv ih).1 % d, Nat.mod_lt _ hd0⟩ : Fin d) = ih := by
  ext; dsimp [packGrid2D]
  rw [mul_comm iv.1 d, Nat.mul_add_mod, Nat.mod_eq_of_lt ih.2]

private def wvGrid2D {g d M₁ M₂ : ℕ} (hd0 : 0 < d)
    (σ : ZMod M₁ × ZMod M₂ → Fin g) (hact : ∀ z, (σ z).1 < d ^ 2)
    (z : ZMod M₁ × ZMod M₂) : Fin d :=
  ⟨(σ z).1 / d, (Nat.div_lt_iff_lt_mul hd0).mpr (by simpa [sq] using hact z)⟩

private def whGrid2D {g d M₁ M₂ : ℕ} (hd0 : 0 < d)
    (σ : ZMod M₁ × ZMod M₂ → Fin g) (z : ZMod M₁ × ZMod M₂) : Fin d :=
  ⟨(σ z).1 % d, Nat.mod_lt _ hd0⟩

private def setRow2D {g d M₁ M₂ : ℕ} [NeZero M₂] (hd : d ^ 2 ≤ g) (hd0 : 0 < d)
    (σ : ZMod M₁ × ZMod M₂ → Fin g) (hact : ∀ z, (σ z).1 < d ^ 2)
    (i₀ : ZMod M₁) (r : Fin M₂ → Fin d) : ZMod M₁ × ZMod M₂ → Fin g :=
  fun z ↦
    if z.1 = i₀ then packGrid2D hd (wvGrid2D hd0 σ hact z) (r ⟨z.2.val, ZMod.val_lt z.2⟩)
    else σ z

private lemma setRow2D_act {g d M₁ M₂ : ℕ} [NeZero M₂] (hd : d ^ 2 ≤ g) (hd0 : 0 < d)
    (σ : ZMod M₁ × ZMod M₂ → Fin g) (hact : ∀ z, (σ z).1 < d ^ 2)
    (i₀ : ZMod M₁) (r : Fin M₂ → Fin d) (z : ZMod M₁ × ZMod M₂) :
    (setRow2D hd hd0 σ hact i₀ r z).1 < d ^ 2 := by
  dsimp [setRow2D]
  split_ifs
  · exact packGrid2D_lt hd _ _
  · exact hact z

private def setCol2D {g d M₁ M₂ : ℕ} [NeZero M₁] (hd : d ^ 2 ≤ g) (hd0 : 0 < d)
    (σ : ZMod M₁ × ZMod M₂ → Fin g)
    (j₀ : ZMod M₂) (c : Fin M₁ → Fin d) : ZMod M₁ × ZMod M₂ → Fin g :=
  fun z ↦
    if z.2 = j₀ then packGrid2D hd (c ⟨z.1.val, ZMod.val_lt z.1⟩) (whGrid2D hd0 σ z)
    else σ z

private lemma setCol2D_act {g d M₁ M₂ : ℕ} [NeZero M₁] (hd : d ^ 2 ≤ g) (hd0 : 0 < d)
    (σ : ZMod M₁ × ZMod M₂ → Fin g) (hact : ∀ z, (σ z).1 < d ^ 2)
    (j₀ : ZMod M₂) (c : Fin M₁ → Fin d) (z : ZMod M₁ × ZMod M₂) :
    (setCol2D hd hd0 σ j₀ c z).1 < d ^ 2 := by
  dsimp [setCol2D]
  split_ifs
  · exact packGrid2D_lt hd _ _
  · exact hact z

private lemma stringBond_row_step {g n d L₀ M₁ M₂ : ℕ} [NeZero M₂]
    (hn : 1 ≤ n) (hL₀ : 1 ≤ L₀) (hM₁ : L₀ + 1 ≤ M₁) (hM₂ : L₀ + 1 ≤ M₂)
    (hd : d ^ 2 ≤ g) (hd0 : 0 < d)
    {B : Fin d → Matrix (Fin n) (Fin n) ℂ} (hB : wordSpan B L₀ = ⊤)
    {ψ : TorusSpace2D g M₁ M₂}
    (hψ : ∀ (x : ZMod M₁) (y : ZMod M₂) (σ : ZMod M₁ × ZMod M₂ → Fin g),
      (fun α : Fin (L₀ + 1) × Fin (L₀ + 1) → Fin g ↦
        ψ.ofLp (patchUpdate2D (L := L₀ + 1) x y σ α)) ∈
        LinearMap.range (pepsSquareGamma2D (L := L₀ + 1) (stringBondTensor2D B B)))
    (u_h : Fin M₂ → Fin d) (σ : ZMod M₁ × ZMod M₂ → Fin g) (hact : ∀ z, (σ z).1 < d ^ 2)
    (i₀ : ZMod M₁) :
    ψ.ofLp σ * (wordProd B u_h).trace =
      (wordProd B (fun j : Fin M₂ ↦ whGrid2D hd0 σ (i₀, (j.1 : ZMod M₂)))).trace *
        ψ.ofLp (setRow2D hd hd0 σ hact i₀ u_h) := by
  classical
  let φ : EuclideanSpace ℂ (Fin M₂ → Fin d) :=
    WithLp.toLp 2 fun r ↦ ψ.ofLp (setRow2D hd hd0 σ hact i₀ r)
  have hφ_ker : mpsParentHamiltonian B (L := L₀) hM₂ φ = 0 := by
    rw [mpsParentHamiltonian_def]
    simp only [sum_apply]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    ext w
    let v_rest : MpsRestSite M₂ L₀ hM₂ y → Fin d := (mpsSplitConfig hM₂ y w).2
    have := (mpsRangeSubmodule B (L₀ + 1))ᗮ.isClosed_of_finiteDimensional.completeSpace_coe
    have : (mpsRangeSubmodule B (L₀ + 1))ᗮ.HasOrthogonalProjection := .ofCompleteSpace _
    change ((mpsRangeSubmodule B (L₀ + 1))ᗮ.starProjection
      (mpsSliceBlock hM₂ y φ v_rest)).ofLp ((mpsSplitConfig hM₂ y w).1) = 0
    rw [Submodule.starProjection_orthogonal_apply_eq_zero]
    · rfl
    · rw [mem_mpsRangeSubmodule_iff]
      let rBase : Fin M₂ → Fin d := (mpsSplitConfig hM₂ y).symm (fun _ ↦ ⟨0, hd0⟩, v_rest)
      obtain ⟨X, hX⟩ := hψ i₀ y (setRow2D hd hd0 σ hact i₀ rBase)
      let rowFactor (b : PEPS2DBdryIdx n (L₀ + 1) (L₀ + 1)) (r : Fin (L₀ + 1) → Fin d) : ℂ :=
        (∏ i ∈ Finset.univ.erase (0 : Fin (L₀ + 1)),
          wordProd B (fun j : Fin (L₀ + 1) ↦
            whGrid2D hd0 (setRow2D hd hd0 σ hact i₀ rBase)
              (patchCoord2D (L := L₀ + 1) i₀ y (i, j)))
            (b.1 i) (b.2.1 i)) *
        (∏ j : Fin (L₀ + 1),
          wordProd B (fun i : Fin (L₀ + 1) ↦
            if i = 0 then r j else wvGrid2D hd0 σ hact (patchCoord2D (L := L₀ + 1) i₀ y (i, j)))
            (b.2.2.1 j) (b.2.2.2 j))
      let rConst : Fin (L₀ + 1) → Fin d := fun j ↦
        wvGrid2D hd0 σ hact (patchCoord2D (L := L₀ + 1) i₀ y (0, j))
      let Y : Matrix (Fin n) (Fin n) ℂ := fun r l ↦
        ∑ b : PEPS2DBdryIdx n (L₀ + 1) (L₀ + 1),
          X b * (if b.1 0 = l ∧ b.2.1 0 = r then rowFactor b rConst else 0)
      refine ⟨Y, ?_⟩
      ext u
      rw [mpsGamma_apply]
      let α_u : Fin (L₀ + 1) × Fin (L₀ + 1) → Fin g := fun p ↦
        if p.1 = 0 then
          packGrid2D hd (wvGrid2D hd0 σ hact (patchCoord2D (L := L₀ + 1) i₀ y (0, p.2))) (u p.2)
        else
          setRow2D hd hd0 σ hact i₀ rBase (patchCoord2D (L := L₀ + 1) i₀ y p)
      have hα_up : patchUpdate2D (L := L₀ + 1) i₀ y (setRow2D hd hd0 σ hact i₀ rBase) α_u =
          setRow2D hd hd0 σ hact i₀ ((mpsSplitConfig hM₂ y).symm (u, v_rest)) := by
        funext z
        by_cases hz : z ∈ Set.range (patchCoord2D (L := L₀ + 1) i₀ y)
        · rcases hz with ⟨p, rfl⟩
          rw [patchUpdate2D_patchCoord_eq hM₁ hM₂]
          dsimp [α_u]
          split_ifs with hp0
          · have hp_eq : p = (0, p.2) := Prod.ext hp0 rfl
            rw [hp_eq, patchCoord2D_def]
            dsimp [setRow2D]
            simp only [Nat.cast_zero, add_zero, ↓reduceIte]
            congr 1
            have hsite : (⟨(y + (p.2.1 : ZMod M₂)).val, ZMod.val_lt _⟩ : Fin M₂) =
                ringSite M₂ y p.2.1 := rfl
            rw [hsite]
            exact (congr_fun (congr_arg Prod.fst
              ((mpsSplitConfig hM₂ y).apply_symm_apply (u, v_rest))) p.2).symm
          · rw [patchCoord2D_def]
            dsimp [setRow2D]
            have hne_i : i₀ + (p.1.1 : ZMod M₁) ≠ i₀ := by
              intro heq
              have hv := congr_arg ZMod.val (add_left_cancel (heq.trans (add_zero i₀).symm))
              rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le p.1.2 hM₁), ZMod.val_zero] at hv
              exact hp0 (Fin.ext hv)
            rw [ite_eq_right hne_i, ite_eq_right hne_i]
        · rw [patchUpdate2D_of_not_mem_eq i₀ y _ _ hz]
          dsimp [setRow2D]
          split_ifs with hzi
          · congr 1
            have hnot_blk : (⟨z.2.val, ZMod.val_lt z.2⟩ : Fin M₂) ∉
                Set.range (mpsSiteBlock M₂ L₀ hM₂ y) := by
              rintro ⟨j, hj⟩
              apply hz
              refine ⟨(0, j), ?_⟩
              rw [patchCoord2D_def]
              ext
              · simp [hzi]
              · have hval : (y + (j.1 : ZMod M₂)).val = z.2.val := congr_arg Fin.val hj
                have hmod := congr_arg (fun m : ℕ ↦ (m : ZMod M₂)) hval
                rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hmod
                simpa using hmod
            let sRest : MpsRestSite M₂ L₀ hM₂ y := ⟨⟨z.2.val, ZMod.val_lt z.2⟩, hnot_blk⟩
            have h1 := congr_fun (congr_arg Prod.snd
              ((mpsSplitConfig hM₂ y).apply_symm_apply (fun _ ↦ ⟨0, hd0⟩, v_rest))) sRest
            have h2 := congr_fun (congr_arg Prod.snd
              ((mpsSplitConfig hM₂ y).apply_symm_apply (u, v_rest))) sRest
            exact h1.trans h2.symm
          · rfl
      have hev := congr_fun hX α_u
      rw [hα_up] at hev
      change _ = φ.ofLp ((mpsSplitConfig hM₂ y).symm (u, v_rest))
      dsimp [φ, WithLp.toLp]
      rw [← hev, pepsSquareGamma2D_apply]
      let wvGrid : Fin (L₀ + 1) × Fin (L₀ + 1) → Fin d := fun p ↦
        wvGrid2D hd0 σ hact (patchCoord2D (L := L₀ + 1) i₀ y p)
      let whGrid : Fin (L₀ + 1) × Fin (L₀ + 1) → Fin d := fun p ↦
        if p.1 = 0 then u p.2
        else whGrid2D hd0 (setRow2D hd hd0 σ hact i₀ rBase) (patchCoord2D (L := L₀ + 1) i₀ y p)
      have hα_embed : α_u = embedGrid2D hd wvGrid whGrid := by
        funext p
        ext
        rw [embedGrid2D_apply]
        dsimp [α_u, wvGrid, whGrid, packGrid2D]
        split_ifs with hp0
        · have hp_eq : p = (0, p.2) := Prod.ext hp0 rfl
          rw [hp_eq]
        · have hdiv : (wvGrid2D hd0 σ hact (patchCoord2D (L := L₀ + 1) i₀ y p)).1 =
              (setRow2D hd hd0 σ hact i₀ rBase (patchCoord2D (L := L₀ + 1) i₀ y p)).1 / d := by
            dsimp [setRow2D, wvGrid2D]
            have hne_i : (patchCoord2D (L := L₀ + 1) i₀ y p).1 ≠ i₀ := by
              rw [patchCoord2D_def]
              intro heq
              have hv := congr_arg ZMod.val (add_left_cancel (heq.trans (add_zero i₀).symm))
              rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le p.1.2 hM₁), ZMod.val_zero] at hv
              exact hp0 (Fin.ext hv)
            rw [ite_eq_right hne_i]
          dsimp [whGrid2D]
          rw [hdiv, mul_comm _ d, Nat.div_add_mod]
      rw [hα_embed]
      simp_rw [pepsSquareContract_stringBond_embedGrid B B hd _ wvGrid whGrid]
      change ∑ r : Fin n, ∑ l : Fin n,
        (∑ b, X b * (if b.1 0 = l ∧ b.2.1 0 = r then rowFactor b rConst else 0)) *
          wordProd B u l r = _
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm).trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← Finset.mul_prod_erase Finset.univ
        (fun i : Fin (L₀ + 1) ↦ wordProd B (fun j ↦ whGrid (i, j)) (b.1 i) (b.2.1 i))
        (Finset.mem_univ (0 : Fin (L₀ + 1)))]
      have hrow0 : (fun j : Fin (L₀ + 1) ↦ whGrid (0, j)) = u := by
        funext j; simp [whGrid]
      have hrowRest : (∏ i ∈ Finset.univ.erase (0 : Fin (L₀ + 1)),
          wordProd B (fun j ↦ whGrid (i, j)) (b.1 i) (b.2.1 i)) =
          ∏ i ∈ Finset.univ.erase (0 : Fin (L₀ + 1)),
            wordProd B (fun j : Fin (L₀ + 1) ↦
              whGrid2D hd0 (setRow2D hd hd0 σ hact i₀ rBase)
                (patchCoord2D (L := L₀ + 1) i₀ y (i, j)))
              (b.1 i) (b.2.1 i) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        congr 1; funext j; simp [whGrid, Finset.ne_of_mem_erase hi]
      have hcolSame : (∏ j : Fin (L₀ + 1),
          wordProd B (fun i ↦ wvGrid (i, j)) (b.2.2.1 j) (b.2.2.2 j)) =
          ∏ j : Fin (L₀ + 1),
            wordProd B (fun i : Fin (L₀ + 1) ↦
              if i = 0 then rConst j
              else wvGrid2D hd0 σ hact (patchCoord2D (L := L₀ + 1) i₀ y (i, j)))
              (b.2.2.1 j) (b.2.2.2 j) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        congr 1; funext i; split_ifs with hi0
        · subst hi0; rfl
        · rfl
      rw [hrow0, hrowRest, hcolSame]
      symm
      have hrf :
          X b *
            ((wordProd B u (b.1 0) (b.2.1 0) *
              ∏ i ∈ Finset.univ.erase (0 : Fin (L₀ + 1)),
                wordProd B (fun j : Fin (L₀ + 1) ↦
                  whGrid2D hd0 (setRow2D hd hd0 σ hact i₀ rBase)
                    (patchCoord2D (L := L₀ + 1) i₀ y (i, j)))
                  (b.1 i) (b.2.1 i)) *
            ∏ j : Fin (L₀ + 1),
              wordProd B (fun i : Fin (L₀ + 1) ↦
                if i = 0 then rConst j
                else wvGrid2D hd0 σ hact (patchCoord2D (L := L₀ + 1) i₀ y (i, j)))
                (b.2.2.1 j) (b.2.2.2 j)) =
          X b * (wordProd B u (b.1 0) (b.2.1 0) * rowFactor b rConst) := by
        dsimp [rowFactor]; ring
      rw [hrf]
      calc
        X b * (wordProd B u (b.1 0) (b.2.1 0) * rowFactor b rConst)
            = ∑ r : Fin n, ∑ l : Fin n,
                X b * (if b.1 0 = l ∧ b.2.1 0 = r then rowFactor b rConst else 0) *
                  wordProd B u l r := by
              rw [Finset.sum_eq_single (b.2.1 0)
                (fun r _ hr ↦ Finset.sum_eq_zero fun l _ ↦ by simp [Ne.symm hr])
                (fun hm ↦ absurd (Finset.mem_univ _) hm)]
              rw [Finset.sum_eq_single (b.1 0)
                (fun l _ hl ↦ by simp [Ne.symm hl])
                (fun hm ↦ absurd (Finset.mem_univ _) hm)]
              simp; ring
        _ = ∑ l : Fin n, ∑ r : Fin n,
              X b * (if b.1 0 = l ∧ b.2.1 0 = r then rowFactor b rConst else 0) *
                wordProd B u l r := Finset.sum_comm
  have hφ_mem : φ ∈ Submodule.span ℂ {mpsStateVec (M := M₂) B} := by
    rw [← mps_unique_ground_state_of_injective hn hL₀ hM₂
      ((injective_mpsGamma_iff_wordSpan_eq_top B).mpr hB)]
    exact hφ_ker
  rcases Submodule.mem_span_singleton.mp hφ_mem with ⟨c, hc⟩
  let rOrig : Fin M₂ → Fin d := fun j ↦ whGrid2D hd0 σ (i₀, (j.1 : ZMod M₂))
  have hset_orig : setRow2D hd hd0 σ hact i₀ rOrig = σ := by
    funext z
    dsimp [setRow2D, rOrig]
    split_ifs with hzi
    · have hcast : ((⟨z.2.val, ZMod.val_lt z.2⟩ : Fin M₂).1 : ZMod M₂) = z.2 :=
        ZMod.natCast_zmod_val z.2
      have hz_eq : (i₀, ((⟨z.2.val, ZMod.val_lt z.2⟩ : Fin M₂).1 : ZMod M₂)) = z :=
        Prod.ext hzi.symm hcast
      rw [hz_eq]
      ext
      dsimp [packGrid2D, wvGrid2D, whGrid2D]
      rw [mul_comm]
      exact Nat.div_add_mod _ _
    · rfl
  have hev1 := congr_arg WithLp.ofLp hc
  have h1 := congr_fun hev1 rOrig
  have h2 := congr_fun hev1 u_h
  dsimp [φ, WithLp.toLp] at h1 h2
  rw [hset_orig] at h1
  rw [← h1, ← h2]
  ring

private lemma stringBond_col_step {g n d L₀ M₁ M₂ : ℕ} [NeZero M₁]
    (hn : 1 ≤ n) (hL₀ : 1 ≤ L₀) (hM₁ : L₀ + 1 ≤ M₁) (hM₂ : L₀ + 1 ≤ M₂)
    (hd : d ^ 2 ≤ g) (hd0 : 0 < d)
    {B : Fin d → Matrix (Fin n) (Fin n) ℂ} (hB : wordSpan B L₀ = ⊤)
    {ψ : TorusSpace2D g M₁ M₂}
    (hψ : ∀ (x : ZMod M₁) (y : ZMod M₂) (σ : ZMod M₁ × ZMod M₂ → Fin g),
      (fun α : Fin (L₀ + 1) × Fin (L₀ + 1) → Fin g ↦
        ψ.ofLp (patchUpdate2D (L := L₀ + 1) x y σ α)) ∈
        LinearMap.range (pepsSquareGamma2D (L := L₀ + 1) (stringBondTensor2D B B)))
    (u_v : Fin M₁ → Fin d) (σ : ZMod M₁ × ZMod M₂ → Fin g) (hact : ∀ z, (σ z).1 < d ^ 2)
    (j₀ : ZMod M₂) :
    ψ.ofLp σ * (wordProd B u_v).trace =
      (wordProd B (fun i : Fin M₁ ↦ wvGrid2D hd0 σ hact ((i.1 : ZMod M₁), j₀))).trace *
        ψ.ofLp (setCol2D hd hd0 σ j₀ u_v) := by
  classical
  let φ : EuclideanSpace ℂ (Fin M₁ → Fin d) :=
    WithLp.toLp 2 fun c ↦ ψ.ofLp (setCol2D hd hd0 σ j₀ c)
  have hφ_ker : mpsParentHamiltonian B (L := L₀) hM₁ φ = 0 := by
    rw [mpsParentHamiltonian_def]
    simp only [sum_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    ext w
    let v_rest : MpsRestSite M₁ L₀ hM₁ x → Fin d := (mpsSplitConfig hM₁ x w).2
    have := (mpsRangeSubmodule B (L₀ + 1))ᗮ.isClosed_of_finiteDimensional.completeSpace_coe
    have : (mpsRangeSubmodule B (L₀ + 1))ᗮ.HasOrthogonalProjection := .ofCompleteSpace _
    change ((mpsRangeSubmodule B (L₀ + 1))ᗮ.starProjection
      (mpsSliceBlock hM₁ x φ v_rest)).ofLp ((mpsSplitConfig hM₁ x w).1) = 0
    rw [Submodule.starProjection_orthogonal_apply_eq_zero]
    · rfl
    · rw [mem_mpsRangeSubmodule_iff]
      let cBase : Fin M₁ → Fin d := (mpsSplitConfig hM₁ x).symm (fun _ ↦ ⟨0, hd0⟩, v_rest)
      obtain ⟨X, hX⟩ := hψ x j₀ (setCol2D hd hd0 σ j₀ cBase)
      let colFactor (b : PEPS2DBdryIdx n (L₀ + 1) (L₀ + 1)) (c : Fin (L₀ + 1) → Fin d) : ℂ :=
        (∏ i : Fin (L₀ + 1),
          wordProd B (fun j : Fin (L₀ + 1) ↦
            if j = 0 then c i else whGrid2D hd0 σ (patchCoord2D (L := L₀ + 1) x j₀ (i, j)))
            (b.1 i) (b.2.1 i)) *
        (∏ j ∈ Finset.univ.erase (0 : Fin (L₀ + 1)),
          wordProd B (fun i : Fin (L₀ + 1) ↦
            wvGrid2D hd0 (setCol2D hd hd0 σ j₀ cBase) (setCol2D_act hd hd0 σ hact j₀ cBase)
              (patchCoord2D (L := L₀ + 1) x j₀ (i, j)))
            (b.2.2.1 j) (b.2.2.2 j))
      let cConst : Fin (L₀ + 1) → Fin d := fun i ↦
        whGrid2D hd0 σ (patchCoord2D (L := L₀ + 1) x j₀ (i, 0))
      let Y : Matrix (Fin n) (Fin n) ℂ := fun r l ↦
        ∑ b : PEPS2DBdryIdx n (L₀ + 1) (L₀ + 1),
          X b * (if b.2.2.1 0 = l ∧ b.2.2.2 0 = r then colFactor b cConst else 0)
      refine ⟨Y, ?_⟩
      ext u
      rw [mpsGamma_apply]
      let α_u : Fin (L₀ + 1) × Fin (L₀ + 1) → Fin g := fun p ↦
        if p.2 = 0 then
          packGrid2D hd (u p.1) (whGrid2D hd0 σ (patchCoord2D (L := L₀ + 1) x j₀ (p.1, 0)))
        else
          setCol2D hd hd0 σ j₀ cBase (patchCoord2D (L := L₀ + 1) x j₀ p)
      have hα_up : patchUpdate2D (L := L₀ + 1) x j₀ (setCol2D hd hd0 σ j₀ cBase) α_u =
          setCol2D hd hd0 σ j₀ ((mpsSplitConfig hM₁ x).symm (u, v_rest)) := by
        funext z
        by_cases hz : z ∈ Set.range (patchCoord2D (L := L₀ + 1) x j₀)
        · rcases hz with ⟨p, rfl⟩
          rw [patchUpdate2D_patchCoord_eq hM₁ hM₂]
          dsimp [α_u]
          split_ifs with hp0
          · have hp_eq : p = (p.1, 0) := Prod.ext rfl hp0
            rw [hp_eq, patchCoord2D_def]
            dsimp [setCol2D]
            simp only [Nat.cast_zero, add_zero, ↓reduceIte]
            congr 1
            have hsite : (⟨(x + (p.1.1 : ZMod M₁)).val, ZMod.val_lt _⟩ : Fin M₁) =
                ringSite M₁ x p.1.1 := rfl
            rw [hsite]
            exact (congr_fun (congr_arg Prod.fst
              ((mpsSplitConfig hM₁ x).apply_symm_apply (u, v_rest))) p.1).symm
          · rw [patchCoord2D_def]
            dsimp [setCol2D]
            have hne_j : j₀ + (p.2.1 : ZMod M₂) ≠ j₀ := by
              intro heq
              have hv := congr_arg ZMod.val (add_left_cancel (heq.trans (add_zero j₀).symm))
              rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le p.2.2 hM₂), ZMod.val_zero] at hv
              exact hp0 (Fin.ext hv)
            rw [ite_eq_right hne_j, ite_eq_right hne_j]
        · rw [patchUpdate2D_of_not_mem_eq x j₀ _ _ hz]
          dsimp [setCol2D]
          split_ifs with hzj
          · congr 1
            have hnot_blk : (⟨z.1.val, ZMod.val_lt z.1⟩ : Fin M₁) ∉
                Set.range (mpsSiteBlock M₁ L₀ hM₁ x) := by
              rintro ⟨i, hi⟩
              apply hz
              refine ⟨(i, 0), ?_⟩
              rw [patchCoord2D_def]
              ext
              · have hval : (x + (i.1 : ZMod M₁)).val = z.1.val := congr_arg Fin.val hi
                have hmod := congr_arg (fun m : ℕ ↦ (m : ZMod M₁)) hval
                rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hmod
                simpa using hmod
              · simp [hzj]
            let sRest : MpsRestSite M₁ L₀ hM₁ x := ⟨⟨z.1.val, ZMod.val_lt z.1⟩, hnot_blk⟩
            have h1 := congr_fun (congr_arg Prod.snd
              ((mpsSplitConfig hM₁ x).apply_symm_apply (fun _ ↦ ⟨0, hd0⟩, v_rest))) sRest
            have h2 := congr_fun (congr_arg Prod.snd
              ((mpsSplitConfig hM₁ x).apply_symm_apply (u, v_rest))) sRest
            exact h1.trans h2.symm
          · rfl
      have hev := congr_fun hX α_u
      rw [hα_up] at hev
      change _ = φ.ofLp ((mpsSplitConfig hM₁ x).symm (u, v_rest))
      dsimp [φ, WithLp.toLp]
      rw [← hev, pepsSquareGamma2D_apply]
      let wvGrid : Fin (L₀ + 1) × Fin (L₀ + 1) → Fin d := fun p ↦
        if p.2 = 0 then u p.1
        else wvGrid2D hd0 (setCol2D hd hd0 σ j₀ cBase) (setCol2D_act hd hd0 σ hact j₀ cBase)
          (patchCoord2D (L := L₀ + 1) x j₀ p)
      let whGrid : Fin (L₀ + 1) × Fin (L₀ + 1) → Fin d := fun p ↦
        whGrid2D hd0 σ (patchCoord2D (L := L₀ + 1) x j₀ p)
      have hα_embed : α_u = embedGrid2D hd wvGrid whGrid := by
        funext p
        ext
        rw [embedGrid2D_apply]
        dsimp [α_u, wvGrid, whGrid, packGrid2D]
        split_ifs with hp0
        · have hp_eq : p = (p.1, 0) := Prod.ext rfl hp0
          rw [hp_eq]
        · have hmod : (whGrid2D hd0 σ (patchCoord2D (L := L₀ + 1) x j₀ p)).1 =
              (setCol2D hd hd0 σ j₀ cBase (patchCoord2D (L := L₀ + 1) x j₀ p)).1 % d := by
            dsimp [setCol2D, whGrid2D]
            have hne_j : (patchCoord2D (L := L₀ + 1) x j₀ p).2 ≠ j₀ := by
              rw [patchCoord2D_def]
              intro heq
              have hv := congr_arg ZMod.val (add_left_cancel (heq.trans (add_zero j₀).symm))
              rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le p.2.2 hM₂), ZMod.val_zero] at hv
              exact hp0 (Fin.ext hv)
            rw [ite_eq_right hne_j]
          dsimp [wvGrid2D]
          rw [hmod, mul_comm _ d, Nat.div_add_mod]
      rw [hα_embed]
      simp_rw [pepsSquareContract_stringBond_embedGrid B B hd _ wvGrid whGrid]
      change ∑ r : Fin n, ∑ l : Fin n,
        (∑ b, X b * (if b.2.2.1 0 = l ∧ b.2.2.2 0 = r then colFactor b cConst else 0)) *
          wordProd B u l r = _
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm).trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← Finset.mul_prod_erase Finset.univ
        (fun j : Fin (L₀ + 1) ↦ wordProd B (fun i ↦ wvGrid (i, j)) (b.2.2.1 j) (b.2.2.2 j))
        (Finset.mem_univ (0 : Fin (L₀ + 1)))]
      have hcol0 : (fun i : Fin (L₀ + 1) ↦ wvGrid (i, 0)) = u := by
        funext i; simp [wvGrid]
      have hcolRest : (∏ j ∈ Finset.univ.erase (0 : Fin (L₀ + 1)),
          wordProd B (fun i ↦ wvGrid (i, j)) (b.2.2.1 j) (b.2.2.2 j)) =
          ∏ j ∈ Finset.univ.erase (0 : Fin (L₀ + 1)),
            wordProd B (fun i : Fin (L₀ + 1) ↦
              wvGrid2D hd0 (setCol2D hd hd0 σ j₀ cBase) (setCol2D_act hd hd0 σ hact j₀ cBase)
                (patchCoord2D (L := L₀ + 1) x j₀ (i, j)))
              (b.2.2.1 j) (b.2.2.2 j) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        congr 1; funext i; simp [wvGrid, Finset.ne_of_mem_erase hj]
      have hrowSame : (∏ i : Fin (L₀ + 1),
          wordProd B (fun j ↦ whGrid (i, j)) (b.1 i) (b.2.1 i)) =
          ∏ i : Fin (L₀ + 1),
            wordProd B (fun j : Fin (L₀ + 1) ↦
              if j = 0 then cConst i else whGrid2D hd0 σ (patchCoord2D (L := L₀ + 1) x j₀ (i, j)))
              (b.1 i) (b.2.1 i) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        congr 1; funext j; split_ifs with hj0
        · subst hj0; rfl
        · rfl
      rw [hcol0, hcolRest, hrowSame]
      symm
      have hcf :
          X b *
            ((∏ i : Fin (L₀ + 1),
              wordProd B (fun j : Fin (L₀ + 1) ↦
                if j = 0 then cConst i else whGrid2D hd0 σ (patchCoord2D (L := L₀ + 1) x j₀ (i, j)))
                (b.1 i) (b.2.1 i)) *
            (wordProd B u (b.2.2.1 0) (b.2.2.2 0) *
              ∏ j ∈ Finset.univ.erase (0 : Fin (L₀ + 1)),
                wordProd B (fun i : Fin (L₀ + 1) ↦
                  wvGrid2D hd0 (setCol2D hd hd0 σ j₀ cBase) (setCol2D_act hd hd0 σ hact j₀ cBase)
                    (patchCoord2D (L := L₀ + 1) x j₀ (i, j)))
                  (b.2.2.1 j) (b.2.2.2 j))) =
          X b * (wordProd B u (b.2.2.1 0) (b.2.2.2 0) * colFactor b cConst) := by
        dsimp [colFactor]; ring
      rw [hcf]
      calc
        X b * (wordProd B u (b.2.2.1 0) (b.2.2.2 0) * colFactor b cConst)
            = ∑ r : Fin n, ∑ l : Fin n,
                X b * (if b.2.2.1 0 = l ∧ b.2.2.2 0 = r then colFactor b cConst else 0) *
                  wordProd B u l r := by
              rw [Finset.sum_eq_single (b.2.2.2 0)
                (fun r _ hr ↦ Finset.sum_eq_zero fun l _ ↦ by simp [Ne.symm hr])
                (fun hm ↦ absurd (Finset.mem_univ _) hm)]
              rw [Finset.sum_eq_single (b.2.2.1 0)
                (fun l _ hl ↦ by simp [Ne.symm hl])
                (fun hm ↦ absurd (Finset.mem_univ _) hm)]
              simp; ring
        _ = ∑ l : Fin n, ∑ r : Fin n,
              X b * (if b.2.2.1 0 = l ∧ b.2.2.2 0 = r then colFactor b cConst else 0) *
                wordProd B u l r := Finset.sum_comm
  have hφ_mem : φ ∈ Submodule.span ℂ {mpsStateVec (M := M₁) B} := by
    rw [← mps_unique_ground_state_of_injective hn hL₀ hM₁
      ((injective_mpsGamma_iff_wordSpan_eq_top B).mpr hB)]
    exact hφ_ker
  rcases Submodule.mem_span_singleton.mp hφ_mem with ⟨c, hc⟩
  let cOrig : Fin M₁ → Fin d := fun i ↦ wvGrid2D hd0 σ hact ((i.1 : ZMod M₁), j₀)
  have hset_orig : setCol2D hd hd0 σ j₀ cOrig = σ := by
    funext z
    dsimp [setCol2D, cOrig]
    split_ifs with hzj
    · have hcast : ((⟨z.1.val, ZMod.val_lt z.1⟩ : Fin M₁).1 : ZMod M₁) = z.1 :=
        ZMod.natCast_zmod_val z.1
      have hz_eq : (((⟨z.1.val, ZMod.val_lt z.1⟩ : Fin M₁).1 : ZMod M₁), j₀) = z :=
        Prod.ext hcast hzj.symm
      rw [hz_eq]
      ext
      dsimp [packGrid2D, wvGrid2D, whGrid2D]
      rw [mul_comm]
      exact Nat.div_add_mod _ _
    · rfl
  have hev1 := congr_arg WithLp.ofLp hc
  have h1 := congr_fun hev1 cOrig
  have h2 := congr_fun hev1 u_v
  dsimp [φ, WithLp.toLp] at h1 h2
  rw [hset_orig] at h1
  rw [← h1, ← h2]
  ring

/-- **Deterministic 2D String-Bond Parent Hamiltonian Uniqueness**: if `1 ≤ n`, `1 ≤ L₀`,
`L₀ + 1 ≤ M₁`, `L₀ + 1 ≤ M₂`, `d ^ 2 ≤ g`, and `wordSpan B L₀ = ⊤`, then for
`A₀ = stringBondTensor2D B B`, `pepsZModTorusVec2D A₀ ≠ 0` and
`LinearMap.ker (pepsParentHamiltonian2D (L := L₀ + 1) A₀) =
  Submodule.span ℂ {pepsZModTorusVec2D A₀}`. -/
theorem stringBond_unique_ground_state {g n d L₀ M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    (hn : 1 ≤ n) (hL₀ : 1 ≤ L₀) (hM₁ : L₀ + 1 ≤ M₁) (hM₂ : L₀ + 1 ≤ M₂) (hd : d ^ 2 ≤ g)
    {B : Fin d → Matrix (Fin n) (Fin n) ℂ} (hB : wordSpan B L₀ = ⊤) :
    let A₀ : PEPS2DTensor g n := stringBondTensor2D B B
    pepsZModTorusVec2D (M₁ := M₁) (M₂ := M₂) A₀ ≠ 0 ∧
      LinearMap.ker (pepsParentHamiltonian2D (L := L₀ + 1) A₀) =
        Submodule.span ℂ {pepsZModTorusVec2D (M₁ := M₁) (M₂ := M₂) A₀} := by
  classical
  intro A₀
  have hd0 : 0 < d := by
    by_contra h0
    have hd_eq : d = 0 := by omega
    subst hd_eq
    have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ wordSpan B L₀ := hB ▸ Submodule.mem_top
    rw [wordSpan_def] at h1
    have hzero : ∀ Z ∈ Submodule.span ℂ (Set.range (wordProd (n := n) (k := L₀) B)), Z = 0 := by
      intro Z hZ
      induction hZ using Submodule.span_induction with
      | mem _ hw => rcases hw with ⟨w, rfl⟩; exact Fin.elim0 (w ⟨0, by omega⟩)
      | zero => rfl
      | add _ _ _ _ iha ihb => rw [iha, ihb, add_zero]
      | smul c _ _ ih => rw [ih, smul_zero]
    have h10 := hzero 1 h1
    have h00 := congr_fun (congr_fun h10 ⟨0, by omega⟩) ⟨0, by omega⟩
    simp at h00
  have hg1 : 1 ≤ g := by nlinarith
  obtain ⟨u_h, hu_h⟩ :=
    exists_wordProd_trace_ne_zero_of_wordSpan_eq_top (M := M₂) hn hL₀ (by omega) hB
  obtain ⟨u_v, hu_v⟩ :=
    exists_wordProd_trace_ne_zero_of_wordSpan_eq_top (M := M₁) hn hL₀ (by omega) hB
  let σ₀ : ZMod M₁ × ZMod M₂ → Fin g := fun z ↦
    packGrid2D hd (u_v ⟨z.1.val, ZMod.val_lt z.1⟩) (u_h ⟨z.2.val, ZMod.val_lt z.2⟩)
  have hσ₀_act : ∀ z : ZMod M₁ × ZMod M₂, (σ₀ z).1 < d ^ 2 := fun z ↦ packGrid2D_lt hd _ _
  have hψ₀_eval : (pepsZModTorusVec2D (M₁ := M₁) (M₂ := M₂) A₀).ofLp σ₀ =
      ((wordProd B u_h).trace) ^ M₁ * ((wordProd B u_v).trace) ^ M₂ := by
    rw [pepsZModTorusVec2D_stringBond_active B B hσ₀_act]
    congr 1
    · have hrow : ∀ i : ZMod M₁,
          (fun j : Fin M₂ ↦ (⟨(σ₀ (i, (j.1 : ZMod M₂))).1 % d,
            Nat.mod_lt _
              (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hσ₀_act)⟩ : Fin d)) = u_h := by
        intro i; funext j
        have hv : (⟨((j.1 : ZMod M₂)).val, ZMod.val_lt _⟩ : Fin M₂) = j :=
          Fin.ext (ZMod.val_natCast_of_lt j.2)
        dsimp [σ₀]; rw [packGrid2D_mod hd hd0, hv]
      have hrow_tr : ∀ i ∈ (Finset.univ : Finset (ZMod M₁)),
          (wordProd B (fun j : Fin M₂ ↦ (⟨(σ₀ (i, (j.1 : ZMod M₂))).1 % d,
            Nat.mod_lt _
              (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hσ₀_act)⟩ : Fin d))).trace =
            (wordProd B u_h).trace := fun i _ ↦ congr_arg (fun w ↦ (wordProd B w).trace) (hrow i)
      rw [Finset.prod_congr rfl hrow_tr, Finset.prod_const, Finset.card_univ, ZMod.card]
    · have hcol : ∀ j : ZMod M₂,
          (fun i : Fin M₁ ↦ (⟨(σ₀ ((i.1 : ZMod M₁), j)).1 / d,
            (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hσ₀_act)).mpr
              (by simpa [sq] using hσ₀_act _)⟩ : Fin d)) = u_v := by
        intro j; funext i
        have hv : (⟨((i.1 : ZMod M₁)).val, ZMod.val_lt _⟩ : Fin M₁) = i :=
          Fin.ext (ZMod.val_natCast_of_lt i.2)
        dsimp [σ₀]; rw [packGrid2D_div hd hd0, hv]
      have hcol_tr : ∀ j ∈ (Finset.univ : Finset (ZMod M₂)),
          (wordProd B (fun i : Fin M₁ ↦ (⟨(σ₀ ((i.1 : ZMod M₁), j)).1 / d,
            (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hσ₀_act)).mpr
              (by simpa [sq] using hσ₀_act _)⟩ : Fin d))).trace =
            (wordProd B u_v).trace := fun j _ ↦ congr_arg (fun w ↦ (wordProd B w).trace) (hcol j)
      rw [Finset.prod_congr rfl hcol_tr, Finset.prod_const, Finset.card_univ, ZMod.card]
  have hψ₀_ne : pepsZModTorusVec2D (M₁ := M₁) (M₂ := M₂) A₀ ≠ 0 := by
    intro h0
    have h0' := congr_fun (congr_arg WithLp.ofLp h0) σ₀
    rw [WithLp.ofLp_zero, Pi.zero_apply, hψ₀_eval] at h0'
    exact mul_ne_zero (pow_ne_zero M₁ hu_h) (pow_ne_zero M₂ hu_v) h0'
  refine ⟨hψ₀_ne, le_antisymm ?_
    ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (pepsParentHamiltonian2D_apply_torusVec_eq_zero hg1 hM₁ hM₂ A₀))⟩
  intro ψ hψ
  rw [LinearMap.mem_ker, pepsParentHamiltonian2D_apply_eq_zero_iff hg1 hM₁ hM₂] at hψ
  have hinact : ∀ σ : ZMod M₁ × ZMod M₂ → Fin g,
      (∃ z : ZMod M₁ × ZMod M₂, d ^ 2 ≤ (σ z).1) → ψ.ofLp σ = 0 := by
    intro σ ⟨z, hzd⟩
    obtain ⟨X, hX⟩ := hψ z.1 z.2 σ
    let α : Fin (L₀ + 1) × Fin (L₀ + 1) → Fin g := fun p ↦ σ (patchCoord2D (L := L₀ + 1) z.1 z.2 p)
    have hup : patchUpdate2D (L := L₀ + 1) z.1 z.2 σ α = σ := by
      funext w
      rw [patchUpdate2D_def]
      split_ifs with hw
      · exact congr_arg σ (Classical.choose_spec hw)
      · rfl
    have hev := congr_fun hX α
    rw [hup, pepsSquareGamma2D_apply] at hev
    rw [← hev]
    refine Finset.sum_eq_zero fun b _ ↦ mul_eq_zero_of_right _ ?_
    rw [pepsSquareContract_def, pepsRectContract_def]
    refine Finset.sum_eq_zero fun h _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
    split_ifs with hb
    · refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (L₀ + 1))) ?_
      refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (L₀ + 1))) ?_
      have h00 : α (0, 0) = σ z := by
        dsimp [α]; rw [patchCoord2D_def]; simp
      dsimp [A₀]
      rw [stringBondTensor2D_apply, h00]
      exact dite_eq_right (not_lt.mpr hzd)
    · rfl
  rw [Submodule.mem_span_singleton]
  refine ⟨ψ.ofLp σ₀ / (pepsZModTorusVec2D (M₁ := M₁) (M₂ := M₂) A₀).ofLp σ₀, ?_⟩
  ext σ
  rw [PiLp.smul_apply, smul_eq_mul]
  by_cases hact : ∀ z : ZMod M₁ × ZMod M₂, (σ z).1 < d ^ 2
  · have hrows_ind : ∀ (S : Finset (ZMod M₁)) (τ : ZMod M₁ × ZMod M₂ → Fin g)
        (hτ : ∀ z, (τ z).1 < d ^ 2),
        ∃ (τ' : ZMod M₁ × ZMod M₂ → Fin g) (hτ' : ∀ z, (τ' z).1 < d ^ 2),
          (∀ z, wvGrid2D hd0 τ' hτ' z = wvGrid2D hd0 τ hτ z) ∧
          (∀ i ∈ S, ∀ j : ZMod M₂, whGrid2D hd0 τ' (i, j) = u_h ⟨j.val, ZMod.val_lt j⟩) ∧
          (∀ i ∉ S, ∀ j : ZMod M₂, whGrid2D hd0 τ' (i, j) = whGrid2D hd0 τ (i, j)) ∧
          ψ.ofLp τ * ((wordProd B u_h).trace) ^ S.card =
            (∏ i ∈ S, (wordProd B (fun j : Fin M₂ ↦ whGrid2D hd0 τ (i, (j.1 : ZMod M₂)))).trace) *
              ψ.ofLp τ' := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro τ hτ
        exact ⟨τ, hτ, fun _ ↦ rfl, fun _ h ↦ absurd h (Finset.notMem_empty _),
          fun _ _ _ ↦ rfl, by simp⟩
      | @insert i₀ S hi₀ ih =>
        intro τ hτ
        obtain ⟨τ₁, hτ₁, hwv₁, hwh_in₁, hwh_out₁, heq₁⟩ := ih τ hτ
        refine ⟨setRow2D hd hd0 τ₁ hτ₁ i₀ u_h, setRow2D_act hd hd0 τ₁ hτ₁ i₀ u_h, ?_, ?_, ?_, ?_⟩
        · intro z
          by_cases hzi : z.1 = i₀
          · have hset : setRow2D hd hd0 τ₁ hτ₁ i₀ u_h z =
                packGrid2D hd (wvGrid2D hd0 τ₁ hτ₁ z) (u_h ⟨z.2.val, ZMod.val_lt z.2⟩) := by
              simp [setRow2D, hzi]
            rw [← hwv₁ z]
            simp only [wvGrid2D, hset, packGrid2D_div hd hd0]
          · have hset : setRow2D hd hd0 τ₁ hτ₁ i₀ u_h z = τ₁ z := by simp [setRow2D, hzi]
            rw [← hwv₁ z]
            simp only [wvGrid2D, hset]
        · intro i hi j
          rcases Finset.mem_insert.mp hi with rfl | hiS
          · have hset : setRow2D hd hd0 τ₁ hτ₁ i u_h (i, j) =
                packGrid2D hd (wvGrid2D hd0 τ₁ hτ₁ (i, j)) (u_h ⟨j.val, ZMod.val_lt j⟩) := by
              simp [setRow2D]
            simp only [whGrid2D, hset, packGrid2D_mod hd hd0]
          · have hne : i ≠ i₀ := fun h ↦ hi₀ (h ▸ hiS)
            have hset : setRow2D hd hd0 τ₁ hτ₁ i₀ u_h (i, j) = τ₁ (i, j) := by
              simp [setRow2D, hne]
            rw [← hwh_in₁ i hiS j]
            simp only [whGrid2D, hset]
        · intro i hi j
          have hne : i ≠ i₀ := fun h ↦ hi (Finset.mem_insert.mpr (Or.inl h))
          have hiS : i ∉ S := fun h ↦ hi (Finset.mem_insert_of_mem h)
          have hset : setRow2D hd hd0 τ₁ hτ₁ i₀ u_h (i, j) = τ₁ (i, j) := by
            simp [setRow2D, hne]
          rw [← hwh_out₁ i hiS j]
          simp only [whGrid2D, hset]
        · calc
            ψ.ofLp τ * ((wordProd B u_h).trace) ^ (insert i₀ S).card
                = (ψ.ofLp τ * ((wordProd B u_h).trace) ^ S.card) * (wordProd B u_h).trace := by
                  rw [Finset.card_insert_of_notMem hi₀, pow_succ]; ring
            _ = ((∏ i ∈ S,
                  (wordProd B (fun j : Fin M₂ ↦ whGrid2D hd0 τ (i, (j.1 : ZMod M₂)))).trace) *
                  ψ.ofLp τ₁) * (wordProd B u_h).trace := by rw [heq₁]
            _ = (∏ i ∈ insert i₀ S,
                  (wordProd B (fun j : Fin M₂ ↦ whGrid2D hd0 τ (i, (j.1 : ZMod M₂)))).trace) *
                  ψ.ofLp (setRow2D hd hd0 τ₁ hτ₁ i₀ u_h) := by
                  rw [Finset.prod_insert hi₀, mul_assoc,
                    stringBond_row_step hn hL₀ hM₁ hM₂ hd hd0 hB hψ u_h τ₁ hτ₁ i₀]
                  have hsame : (fun j : Fin M₂ ↦ whGrid2D hd0 τ₁ (i₀, (j.1 : ZMod M₂))) =
                      fun j : Fin M₂ ↦ whGrid2D hd0 τ (i₀, (j.1 : ZMod M₂)) :=
                    funext fun j ↦ hwh_out₁ i₀ hi₀ _
                  rw [hsame]; ring
    obtain ⟨σ₁, hσ₁_act, hwv₁, hwh₁, _, heq_rows⟩ := hrows_ind Finset.univ σ hact
    have hcols_ind : ∀ (T : Finset (ZMod M₂)) (τ : ZMod M₁ × ZMod M₂ → Fin g)
        (hτ : ∀ z, (τ z).1 < d ^ 2),
        ∃ (τ' : ZMod M₁ × ZMod M₂ → Fin g) (hτ' : ∀ z, (τ' z).1 < d ^ 2),
          (∀ z, whGrid2D hd0 τ' z = whGrid2D hd0 τ z) ∧
          (∀ j ∈ T, ∀ i : ZMod M₁, wvGrid2D hd0 τ' hτ' (i, j) = u_v ⟨i.val, ZMod.val_lt i⟩) ∧
          (∀ j ∉ T, ∀ i : ZMod M₁, wvGrid2D hd0 τ' hτ' (i, j) = wvGrid2D hd0 τ hτ (i, j)) ∧
          ψ.ofLp τ * ((wordProd B u_v).trace) ^ T.card =
            (∏ j ∈ T,
              (wordProd B (fun i : Fin M₁ ↦ wvGrid2D hd0 τ hτ ((i.1 : ZMod M₁), j))).trace) *
              ψ.ofLp τ' := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro τ hτ
        exact ⟨τ, hτ, fun _ ↦ rfl, fun _ h ↦ absurd h (Finset.notMem_empty _),
          fun _ _ _ ↦ rfl, by simp⟩
      | @insert j₀ T hj₀ ih =>
        intro τ hτ
        obtain ⟨τ₁, hτ₁, hwh₁', hwv_in₁, hwv_out₁, heq₁⟩ := ih τ hτ
        refine ⟨setCol2D hd hd0 τ₁ j₀ u_v, setCol2D_act hd hd0 τ₁ hτ₁ j₀ u_v, ?_, ?_, ?_, ?_⟩
        · intro z
          by_cases hzj : z.2 = j₀
          · have hset : setCol2D hd hd0 τ₁ j₀ u_v z =
                packGrid2D hd (u_v ⟨z.1.val, ZMod.val_lt z.1⟩) (whGrid2D hd0 τ₁ z) := by
              simp [setCol2D, hzj]
            rw [← hwh₁' z]
            simp only [whGrid2D, hset, packGrid2D_mod hd hd0]
          · have hset : setCol2D hd hd0 τ₁ j₀ u_v z = τ₁ z := by simp [setCol2D, hzj]
            rw [← hwh₁' z]
            simp only [whGrid2D, hset]
        · intro j hj i
          rcases Finset.mem_insert.mp hj with rfl | hjT
          · have hset : setCol2D hd hd0 τ₁ j u_v (i, j) =
                packGrid2D hd (u_v ⟨i.val, ZMod.val_lt i⟩) (whGrid2D hd0 τ₁ (i, j)) := by
              simp [setCol2D]
            simp only [wvGrid2D, hset, packGrid2D_div hd hd0]
          · have hne : j ≠ j₀ := fun h ↦ hj₀ (h ▸ hjT)
            have hset : setCol2D hd hd0 τ₁ j₀ u_v (i, j) = τ₁ (i, j) := by
              simp [setCol2D, hne]
            rw [← hwv_in₁ j hjT i]
            simp only [wvGrid2D, hset]
        · intro j hj i
          have hne : j ≠ j₀ := fun h ↦ hj (Finset.mem_insert.mpr (Or.inl h))
          have hjT : j ∉ T := fun h ↦ hj (Finset.mem_insert_of_mem h)
          have hset : setCol2D hd hd0 τ₁ j₀ u_v (i, j) = τ₁ (i, j) := by
            simp [setCol2D, hne]
          rw [← hwv_out₁ j hjT i]
          simp only [wvGrid2D, hset]
        · calc
            ψ.ofLp τ * ((wordProd B u_v).trace) ^ (insert j₀ T).card
                = (ψ.ofLp τ * ((wordProd B u_v).trace) ^ T.card) * (wordProd B u_v).trace := by
                  rw [Finset.card_insert_of_notMem hj₀, pow_succ]; ring
            _ = ((∏ j ∈ T,
                  (wordProd B (fun i : Fin M₁ ↦ wvGrid2D hd0 τ hτ ((i.1 : ZMod M₁), j))).trace) *
                  ψ.ofLp τ₁) * (wordProd B u_v).trace := by rw [heq₁]
            _ = (∏ j ∈ insert j₀ T,
                  (wordProd B (fun i : Fin M₁ ↦ wvGrid2D hd0 τ hτ ((i.1 : ZMod M₁), j))).trace) *
                  ψ.ofLp (setCol2D hd hd0 τ₁ j₀ u_v) := by
                  rw [Finset.prod_insert hj₀, mul_assoc,
                    stringBond_col_step hn hL₀ hM₁ hM₂ hd hd0 hB hψ u_v τ₁ hτ₁ j₀]
                  have hsame : (fun i : Fin M₁ ↦ wvGrid2D hd0 τ₁ hτ₁ ((i.1 : ZMod M₁), j₀)) =
                      fun i : Fin M₁ ↦ wvGrid2D hd0 τ hτ ((i.1 : ZMod M₁), j₀) :=
                    funext fun i ↦ hwv_out₁ j₀ hj₀ _
                  rw [hsame]; ring
    obtain ⟨σ₂, hσ₂_act, hwh₂, hwv₂, _, heq_cols⟩ := hcols_ind Finset.univ σ₁ hσ₁_act
    have hσ₂_eq : σ₂ = σ₀ := by
      funext z
      ext
      have hdiv_eq := hwv₂ z.2 (Finset.mem_univ z.2) z.1
      have hmod_eq : whGrid2D hd0 σ₂ z = u_h ⟨z.2.val, ZMod.val_lt z.2⟩ :=
        (hwh₂ z).trans (hwh₁ z.1 (Finset.mem_univ z.1) z.2)
      dsimp [wvGrid2D, whGrid2D, σ₀, packGrid2D] at hdiv_eq hmod_eq ⊢
      have hv1 := congr_arg Fin.val hdiv_eq
      have hv2 := congr_arg Fin.val hmod_eq
      dsimp at hv1 hv2
      rw [← hv1, ← hv2, mul_comm _ d, Nat.div_add_mod]
    rw [hσ₂_eq, Finset.card_univ, ZMod.card] at heq_cols
    rw [Finset.card_univ, ZMod.card] at heq_rows
    have hwv_same : ∀ j : ZMod M₂,
        (fun i : Fin M₁ ↦ wvGrid2D hd0 σ₁ hσ₁_act ((i.1 : ZMod M₁), j)) =
          fun i : Fin M₁ ↦ wvGrid2D hd0 σ hact ((i.1 : ZMod M₁), j) := fun j ↦
      funext fun i ↦ hwv₁ _
    simp_rw [hwv_same] at heq_cols
    have hprod_eq :
        ψ.ofLp σ * (pepsZModTorusVec2D (M₁ := M₁) (M₂ := M₂) A₀).ofLp σ₀ =
          (pepsZModTorusVec2D (M₁ := M₁) (M₂ := M₂) A₀).ofLp σ * ψ.ofLp σ₀ := by
      rw [hψ₀_eval, pepsZModTorusVec2D_stringBond_active B B hact]
      calc
        ψ.ofLp σ * (((wordProd B u_h).trace) ^ M₁ * ((wordProd B u_v).trace) ^ M₂)
            = (ψ.ofLp σ * ((wordProd B u_h).trace) ^ M₁) * ((wordProd B u_v).trace) ^ M₂ := by
              ring
        _ = (∏ i : ZMod M₁,
              (wordProd B (fun j : Fin M₂ ↦ whGrid2D hd0 σ (i, (j.1 : ZMod M₂)))).trace) *
              (ψ.ofLp σ₁ * ((wordProd B u_v).trace) ^ M₂) := by
              rw [heq_rows]; ring
        _ = ((∏ i : ZMod M₁,
              (wordProd B (fun j : Fin M₂ ↦ whGrid2D hd0 σ (i, (j.1 : ZMod M₂)))).trace) *
              (∏ j : ZMod M₂,
                (wordProd B (fun i : Fin M₁ ↦ wvGrid2D hd0 σ hact ((i.1 : ZMod M₁), j))).trace)) *
              ψ.ofLp σ₀ := by
              rw [heq_cols]; ring
    have htorus0 : (pepsZModTorusVec2D (M₁ := M₁) (M₂ := M₂) A₀).ofLp σ₀ ≠ 0 := by
      rw [hψ₀_eval]; exact mul_ne_zero (pow_ne_zero M₁ hu_h) (pow_ne_zero M₂ hu_v)
    rw [div_mul_eq_mul_div, mul_comm]
    exact (eq_div_of_mul_eq htorus0 hprod_eq).symm
  · push Not at hact
    rw [hinact σ hact, pepsZModTorusVec2D_stringBond_of_not_lt B B hact, mul_zero]

end StringBondUniqueness

end Papers.arxiv_2301_08241
