module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Zhao, Yu-Chun Wu, Guo-Ping Guo,
   "Quantum memory error correction computation based on Chamon model", arXiv:2303.05267 (v1),
   https://arxiv.org/abs/2303.05267. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05267.Model
public import Papers.arxiv_2303_05267.LogicalQubits
public import Papers.arxiv_2303_05267.Decoding

/-!
# Code Distance for Pairwise-Coprime Chamon Models (`Section 4`, `Appendix A`)

This module formalizes Definition 2 and analyzes Theorem 3 (`thm_d_coprime`,
`main.tex:463–486, 946–949`) of Zhao, Wu, and Guo (`arXiv:2303.05267v1`), proved under standard
Lean axioms.

## Main definitions and results
- `pauliSymplecticWeight_add_le`, `chamonStabilizerMinDist_le_of_syndrome_zero`,
  `not_mem_chamonStabSpace_of_symplecticPairing_ne_zero`,
  `chamonStabilizerMinDist_le_of_anticomm`: symplectic weight subadditivity and distance upper
  bound criteria linking Definition 2 to `QuantumCode.stabilizerMinDist` (using
  `pauliWeight_pauliHermUnitary` from `Model.lean`).
- `halfPlaneYVecAt`, `halfPlaneYVec`, `halfPlaneYOp`, `card_halfPlaneYVec`,
  `symplecticPairing_stab_halfPlaneYAt`, `chamonSyndrome_halfPlaneYVec`,
  `halfPlaneXVec_dotProduct_halfPlaneYVec`, `halfPlaneZVec_dotProduct_halfPlaneYVec`:
  the half-plane $Y$ operator $Y|_{\mathcal{D}_y^{g_i}}$ of weight $\alpha_z \alpha_x$ and its
  symplectic overlaps.
- `theorem3_coprime_upper_bound`: the valid upper bound
  $d \le \min\{\alpha_x\alpha_y, \alpha_y\alpha_z, \alpha_z\alpha_x\}$ for pairwise coprime
  $(\alpha_x, \alpha_y, \alpha_z)$.
- `coprimeCounterX`, `coprimeCounterZ`, `chamonSyndrome_coprimeCounterOp`,
  `symplecticPairing_coprimeCounterOp_halfPlaneZ2`, `pauliSymplecticWeight_coprimeCounterOp_le`:
  explicit six-piece three-string logical operator on $(m, m + 1, 2m + 1)$ of weight at most
  $10m + 5$.
- `theorem3_coprime_counterexample_family`, `theorem3_coprime_counterexample_10_11_21`,
  `theorem3_coprime_disproof`, `theorem3_coprime_hypotheses_nonvacuous`: refutation of
  the equality claim in Theorem 3 (retaining all Remark 1 hypotheses $1 < \alpha_x, \alpha_y,
  \alpha_z$ and pairwise coprimality), together with non-vacuity of the hypotheses.
-/

namespace Papers.arxiv_2303_05267

open _root_.Matrix QuantumCode

public section

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 :=
  match a with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_cases a with rfl | rfl <;> decide
private lemma zmod2_mul_two (a : ZMod 2) : a * 2 = 0 := by
  rcases zmod2_cases a with rfl | rfl <;> decide
private lemma exMinus_eq_neg {αx αy αz : ℕ} : (exMinus : ChamonSite αx αy αz) = -exPlus := by
  rw [exMinus_def, exPlus_def]; ext <;> simp
private lemma eyMinus_eq_neg {αx αy αz : ℕ} : (eyMinus : ChamonSite αx αy αz) = -eyPlus := by
  rw [eyMinus_def, eyPlus_def]; ext <;> simp
private lemma ezMinus_eq_neg {αx αy αz : ℕ} : (ezMinus : ChamonSite αx αy αz) = -ezPlus := by
  rw [ezMinus_def, ezPlus_def]; ext <;> simp
private lemma nsmul_chamonSite {αx αy αz : ℕ} (k : ℕ) (p : ChamonSite αx αy αz) :
    k • p = ((k : ZMod (2 * αx)) * p.1, (k : ZMod (2 * αy)) * p.2.1,
      (k : ZMod (2 * αz)) * p.2.2) := by
  rcases p with ⟨x, y, z⟩; ext <;> simp [nsmul_eq_mul]
private lemma coordParity_two_mul {n : ℕ} (x : ZMod (2 * n)) : coordParity (2 * x) = 0 := by
  rw [coordParity_def, map_mul, map_ofNat]
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul]
private lemma coordParity_ofNat_two {n : ℕ} : coordParity (2 : ZMod (2 * n)) = 0 := by
  simpa using coordParity_two_mul (1 : ZMod (2 * n))

private lemma zmod_eq_add_two_mul_fin {n : ℕ} [NeZero n] (a b : ZMod (2 * n)) :
    coordParity a = coordParity b ↔ ∃ k : Fin n, a = b + ((2 * k.val : ℕ) : ZMod (2 * n)) := by
  have : NeZero (2 * n) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne n)⟩
  constructor
  · intro h
    have h0 : coordParity (a - b) = 0 := by rw [coordParity_sub, h, sub_self]
    have hcast : ((a - b).val : ZMod 2) = 0 := by
      rw [coordParity_def, ZMod.castHom_apply, ZMod.cast_eq_val] at h0; exact h0
    obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff _ 2).mp hcast
    have hlt : m < n := by have hv : (a - b).val < 2 * n := ZMod.val_lt (a - b); omega
    refine ⟨⟨m, hlt⟩, ?_⟩
    have hab : a - b = ((2 * m : ℕ) : ZMod (2 * n)) := by rw [← hm, ZMod.natCast_zmod_val]
    calc a = b + (a - b) := by abel
      _ = b + ((2 * m : ℕ) : ZMod (2 * n)) := by rw [hab]
  · rintro ⟨k, rfl⟩
    rw [coordParity_add, Nat.cast_mul, Nat.cast_ofNat, coordParity_two_mul_nat, add_zero]

private lemma zmod_two_mul_fin_inj {n : ℕ} [NeZero n] (b : ZMod (2 * n)) :
    Function.Injective (fun k : Fin n => b + ((2 * k.val : ℕ) : ZMod (2 * n))) := by
  have : NeZero (2 * n) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne n)⟩
  intro k₁ k₂ h
  have hv := congrArg ZMod.val (add_left_cancel h)
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at hv
  exact Fin.ext (by omega)

/-! ### Section 1: Definition 2 and symplectic weight / distance criteria -/

/-- Triangle inequality for the symplectic Pauli weight on binary vectors. -/
theorem pauliSymplecticWeight_add_le {ι : Type*} [Fintype ι] (a₁ b₁ a₂ b₂ : ι → ZMod 2) :
    QuantumCode.pauliSymplecticWeight (a₁ + a₂) (b₁ + b₂) ≤
      QuantumCode.pauliSymplecticWeight a₁ b₁ + QuantumCode.pauliSymplecticWeight a₂ b₂ := by
  classical
  simp only [pauliSymplecticWeight_def]
  have hsub :
      (Finset.univ.filter fun i => (a₁ + a₂) i ≠ 0 ∨ (b₁ + b₂) i ≠ 0) ⊆
      (Finset.univ.filter fun i => a₁ i ≠ 0 ∨ b₁ i ≠ 0) ∪
      (Finset.univ.filter fun i => a₂ i ≠ 0 ∨ b₂ i ≠ 0) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply,
      Finset.mem_union] at hi ⊢
    by_contra h; push Not at h
    rcases h with ⟨⟨ha₁, hb₁⟩, ⟨ha₂, hb₂⟩⟩
    rcases hi with ha | hb
    · exact ha (by rw [ha₁, ha₂, add_zero])
    · exact hb (by rw [hb₁, hb₂, add_zero])
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private lemma pauliSymplecticWeight_sum_le {ι κ : Type*} [Fintype ι]
    (S : Finset κ) (f g : κ → ι → ZMod 2) :
    QuantumCode.pauliSymplecticWeight (∑ k ∈ S, f k) (∑ k ∈ S, g k) ≤
      ∑ k ∈ S, QuantumCode.pauliSymplecticWeight (f k) (g k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k S hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, Finset.sum_insert hk]
    exact (pauliSymplecticWeight_add_le _ _ _ _).trans (Nat.add_le_add_left ih _)

private lemma pauliSymplecticWeight_eq_card_eq_one_left {ι : Type*} [Fintype ι] (a : ι → ZMod 2) :
    QuantumCode.pauliSymplecticWeight a 0 = (Finset.univ.filter fun i => a i = 1).card := by
  rw [pauliSymplecticWeight_def]; congr 1; ext i
  rcases zmod2_cases (a i) with h | h <;> simp [h]

private lemma pauliSymplecticWeight_eq_card_eq_one_right {ι : Type*} [Fintype ι] (b : ι → ZMod 2) :
    QuantumCode.pauliSymplecticWeight 0 b = (Finset.univ.filter fun i => b i = 1).card := by
  rw [pauliSymplecticWeight_def]; congr 1; ext i
  rcases zmod2_cases (b i) with h | h <;> simp [h]

private lemma pauliSymplecticWeight_eq_card_eq_one_diag {ι : Type*} [Fintype ι] (c : ι → ZMod 2) :
    QuantumCode.pauliSymplecticWeight c c = (Finset.univ.filter fun i => c i = 1).card := by
  rw [pauliSymplecticWeight_def]; congr 1; ext i
  rcases zmod2_cases (c i) with h | h <;> simp [h]

private lemma pauliSymplecticWeight_siteInd_le {αx αy αz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz] (p : ChamonSite αx αy αz)
    (a b : ChamonData αx αy αz → ZMod 2) (h : ∀ d, a d ≠ 0 ∨ b d ≠ 0 → d.1 = p) :
    QuantumCode.pauliSymplecticWeight a b ≤ 1 := by
  rw [pauliSymplecticWeight_def]
  exact Finset.card_le_one.mpr fun d₁ hd₁ d₂ hd₂ =>
    Subtype.ext ((h d₁ (Finset.mem_filter.mp hd₁).2).trans
      (h d₂ (Finset.mem_filter.mp hd₂).2).symm)

/-- Distance upper bound from a zero-syndrome Pauli operator outside the stabilizer space. -/
theorem chamonStabilizerMinDist_le_of_syndrome_zero {αx αy αz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz]
    {a b : ChamonData αx αy αz → ZMod 2}
    (hsyn : chamonSyndrome a b = 0)
    (hnot : (a, b) ∉ chamonStabSpace αx αy αz) :
    QuantumCode.stabilizerMinDist (chamonStabilizer αx αy αz) ≤
      QuantumCode.pauliSymplecticWeight a b := by
  have hnorm := (chamonSyndrome_eq_zero_iff_mem_normalizer a b).mp hsyn
  have hnotU :
      pauliHermUnitary a b ∉
        Subgroup.center (Matrix.pauliGroup (ChamonData αx αy αz)) ⊔
        (chamonStabilizer αx αy αz).subgroupOf (Matrix.pauliGroup (ChamonData αx αy αz)) := by
    rw [mem_center_sup_chamon_iff, pauliSymplecticRepr_pauliHermUnitary]; exact hnot
  simpa only [pauliWeight_pauliHermUnitary] using
    QuantumCode.stabilizerMinDist_le hnorm hnotU

private lemma symplecticPairing_sum_left {ι κ : Type*} [Fintype ι]
    (S : Finset κ) (a b : κ → ι → ZMod 2) (a' b' : ι → ZMod 2) :
    symplecticPairing (∑ k ∈ S, a k) (∑ k ∈ S, b k) a' b' =
      ∑ k ∈ S, symplecticPairing (a k) (b k) a' b' := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [symplecticPairing_def]
  | @insert k S hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, Finset.sum_insert hk, ← ih]
    simp only [symplecticPairing_def, add_dotProduct]; ring

/-- Any Pauli operator anticommuting with some zero-syndrome operator lies outside
`chamonStabSpace`. -/
theorem not_mem_chamonStabSpace_of_symplecticPairing_ne_zero {αx αy αz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz]
    {a b c d : ChamonData αx αy αz → ZMod 2}
    (hsyn : chamonSyndrome c d = 0)
    (hsp : symplecticPairing a b c d ≠ 0) :
    (a, b) ∉ chamonStabSpace αx αy αz := by
  intro hmem
  obtain ⟨R, hR⟩ := mem_chamonStabSpace_iff.mp hmem
  rcases Prod.ext_iff.mp hR with ⟨rfl, rfl⟩
  rw [symplecticPairing_sum_left] at hsp
  exact hsp (Finset.sum_eq_zero fun s _ => by
    simpa only [chamonSyndrome_def, Pi.zero_apply] using congrFun hsyn s)

/-- Distance upper bound from a pair of anticommuting zero-syndrome operators. -/
theorem chamonStabilizerMinDist_le_of_anticomm {αx αy αz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz]
    {a b c d : ChamonData αx αy αz → ZMod 2}
    (hsyn₁ : chamonSyndrome a b = 0)
    (hsyn₂ : chamonSyndrome c d = 0)
    (hsp : symplecticPairing a b c d ≠ 0) :
    QuantumCode.stabilizerMinDist (chamonStabilizer αx αy αz) ≤
      QuantumCode.pauliSymplecticWeight a b :=
  chamonStabilizerMinDist_le_of_syndrome_zero hsyn₁
    (not_mem_chamonStabSpace_of_symplecticPairing_ne_zero hsyn₂ hsp)

/-! ### Section 2: Half-plane `Y` operator and valid upper bound for Theorem 3 -/

/-- Half-plane $Y$-indicator vector at an arbitrary basepoint $g \in \mathcal{A}$:
supported on data qubits with $d_y = g_y$ and $d_x - g_x, d_z - g_z$ even. -/
def halfPlaneYVecAt {αx αy αz : ℕ} (g : ChamonSite αx αy αz)
    (d : ChamonData αx αy αz) : ZMod 2 :=
  if d.1.2.1 = g.2.1 ∧ coordParity (d.1.1 - g.1) = 0 ∧ coordParity (d.1.2.2 - g.2.2) = 0
  then 1 else 0

@[simp] theorem halfPlaneYVecAt_apply {αx αy αz : ℕ} (g : ChamonSite αx αy αz)
    (d : ChamonData αx αy αz) :
    halfPlaneYVecAt g d =
      if d.1.2.1 = g.2.1 ∧ coordParity (d.1.1 - g.1) = 0 ∧ coordParity (d.1.2.2 - g.2.2) = 0
      then 1 else 0 := by rfl

/-- Half-plane $Y$-indicator vector for $\mathcal{D}_y^{g_i}$ ($i \in \mathrm{Fin}\,4$). -/
def halfPlaneYVec {αx αy αz : ℕ} (i : Fin 4) : ChamonData αx αy αz → ZMod 2 :=
  halfPlaneYVecAt (baseGen αx αy αz i)

theorem halfPlaneYVec_def {αx αy αz : ℕ} (i : Fin 4) :
    halfPlaneYVec (αx := αx) (αy := αy) (αz := αz) i =
      halfPlaneYVecAt (baseGen αx αy αz i) := by rfl

/-- Half-plane logical $Y$ operator $Y|_{\mathcal{D}_y^{g_i}}$ in `Matrix.pauliGroup`. -/
noncomputable def halfPlaneYOp {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (i : Fin 4) : Matrix.pauliGroup (ChamonData αx αy αz) :=
  pauliYUnitary (halfPlaneYVec i)

theorem halfPlaneYOp_def {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz] (i : Fin 4) :
    halfPlaneYOp (αx := αx) (αy := αy) (αz := αz) i = pauliYUnitary (halfPlaneYVec i) := by rfl

/-- Weight of each $Y$ half-plane operator: $|\mathcal{D}_y^{g_i}| = \alpha_z \alpha_x$. -/
theorem card_halfPlaneYVec {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz] (i : Fin 4) :
    QuantumCode.pauliSymplecticWeight (halfPlaneYVec (αx := αx) (αy := αy) (αz := αz) i)
      (halfPlaneYVec i) = αz * αx := by
  rw [pauliSymplecticWeight_eq_card_eq_one_diag]
  have hpar : ∀ kz : Fin αz, ∀ kx : Fin αx,
      siteParity (baseGen αx αy αz i + (2 * kx.val) • exPlus + (2 * kz.val) • ezPlus) = 0 := by
    intro kz kx
    rw [nsmul_chamonSite, nsmul_chamonSite, siteParity_eq_coordParity]
    have hg := siteParity_baseGen αx αy αz i
    rw [siteParity_eq_coordParity] at hg
    simp only [exPlus_def, ezPlus_def, Prod.fst_add, Prod.snd_add, mul_zero, mul_one, add_zero,
      coordParity_add, Nat.cast_mul, Nat.cast_ofNat, coordParity_two_mul_nat]
    exact hg
  symm
  calc αz * αx = (Finset.univ : Finset (Fin αz × Fin αx)).card := by simp [Fintype.card_prod]
    _ = (Finset.univ.filter fun d : ChamonData αx αy αz => halfPlaneYVec i d = 1).card := by
        refine Finset.card_bij
          (fun (p : Fin αz × Fin αx) _ =>
            ⟨baseGen αx αy αz i + (2 * p.2.val) • exPlus + (2 * p.1.val) • ezPlus,
              hpar p.1 p.2⟩) ?_ ?_ ?_
        · intro p _
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [halfPlaneYVec_def, halfPlaneYVecAt_apply, nsmul_chamonSite, exPlus_def,
            ezPlus_def, Prod.fst_add, Prod.snd_add, mul_zero, mul_one, add_zero,
            add_sub_cancel_left, Nat.cast_mul, Nat.cast_ofNat, coordParity_two_mul_nat,
            and_self, ↓reduceIte]
        · rintro ⟨kz₁, kx₁⟩ _ ⟨kz₂, kx₂⟩ _ h
          have hsite := congrArg Subtype.val h
          simp only [nsmul_chamonSite, exPlus_def, ezPlus_def] at hsite
          have hx : (baseGen αx αy αz i).1 + ((2 * kx₁.val : ℕ) : ZMod (2 * αx)) =
              (baseGen αx αy αz i).1 + ((2 * kx₂.val : ℕ) : ZMod (2 * αx)) := by
            simpa using congrArg (fun p => p.1) hsite
          have hz : (baseGen αx αy αz i).2.2 + ((2 * kz₁.val : ℕ) : ZMod (2 * αz)) =
              (baseGen αx αy αz i).2.2 + ((2 * kz₂.val : ℕ) : ZMod (2 * αz)) := by
            simpa using congrArg (fun p => p.2.2) hsite
          exact Prod.ext (zmod_two_mul_fin_inj _ hz) (zmod_two_mul_fin_inj _ hx)
        · intro d hd
          have hd' := (Finset.mem_filter.mp hd).2
          have h10 : (0 : ZMod 2) ≠ 1 := by decide
          simp only [halfPlaneYVec_def, halfPlaneYVecAt_apply] at hd'
          split_ifs at hd' with hc
          · obtain ⟨hy, hx, hz⟩ := hc
            obtain ⟨kx, hkx⟩ := (zmod_eq_add_two_mul_fin d.1.1 _).mp
              (sub_eq_zero.mp (by rwa [coordParity_sub] at hx))
            obtain ⟨kz, hkz⟩ := (zmod_eq_add_two_mul_fin d.1.2.2 _).mp
              (sub_eq_zero.mp (by rwa [coordParity_sub] at hz))
            refine ⟨(kz, kx), Finset.mem_univ _, Subtype.ext ?_⟩
            change baseGen αx αy αz i + (2 * kx.val) • exPlus + (2 * kz.val) • ezPlus = d.1
            rw [nsmul_chamonSite, nsmul_chamonSite]
            ext <;> simp [exPlus_def, ezPlus_def, hkx, hy, hkz]
          · exact absurd hd' h10

/-- Every half-plane $Y$ operator commutes with all Chamon stabilizers. -/
theorem symplecticPairing_stab_halfPlaneYAt {αx αy αz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz]
    (g : ChamonSite αx αy αz) (s : ChamonStabSite αx αy αz) :
    symplecticPairing (stabXVec s) (stabZVec s) (halfPlaneYVecAt g) (halfPlaneYVecAt g) = 0 := by
  rw [symplecticPairing_stab, zmod2_add_self, zmod2_add_self, add_zero, add_zero]
  have h1m1 : ∀ {n : ℕ} (a b : ZMod (2 * n)),
      coordParity (a + 1 - b) = coordParity (a + -1 - b) := fun a b => by
    simp only [coordParity_sub, coordParity_add, coordParity_neg, coordParity_one]
  have hx : halfPlaneYVecAt g ⟨s.1 + exPlus, parity_add_step s exPlus siteParity_exPlus⟩ =
      halfPlaneYVecAt g ⟨s.1 + exMinus, parity_add_step s exMinus siteParity_exMinus⟩ := by
    simp only [halfPlaneYVecAt_apply, Prod.fst_add, Prod.snd_add, exPlus_def, exMinus_def,
      add_zero, h1m1]
  have hz : halfPlaneYVecAt g ⟨s.1 + ezPlus, parity_add_step s ezPlus siteParity_ezPlus⟩ =
      halfPlaneYVecAt g ⟨s.1 + ezMinus, parity_add_step s ezMinus siteParity_ezMinus⟩ := by
    simp only [halfPlaneYVecAt_apply, Prod.fst_add, Prod.snd_add, ezPlus_def, ezMinus_def,
      add_zero, h1m1]
  rw [hx, hz, zmod2_add_self, zmod2_add_self, add_zero]

/-- Every half-plane $Y$ operator has vanishing syndrome. -/
theorem chamonSyndrome_halfPlaneYVec {αx αy αz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz] (i : Fin 4) :
    chamonSyndrome (halfPlaneYVec (αx := αx) (αy := αy) (αz := αz) i) (halfPlaneYVec i) = 0 := by
  funext s; rw [chamonSyndrome_def, halfPlaneYVec_def]
  exact symplecticPairing_stab_halfPlaneYAt (baseGen αx αy αz i) s

/-- Overlap parity of $X|_{\mathcal{D}_x^{g_0}}$ and $Y|_{\mathcal{D}_y^{g_0}}$ is
$\alpha_z \bmod 2$. -/
theorem halfPlaneXVec_dotProduct_halfPlaneYVec {αx αy αz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz] :
    halfPlaneXVec (αx := αx) (αy := αy) (αz := αz) 0 ⬝ᵥ halfPlaneYVec 0 = (αz : ZMod 2) := by
  have h10 : (0 : ZMod 2) ≠ 1 := by decide
  have hdot : halfPlaneXVec (αx := αx) (αy := αy) (αz := αz) 0 ⬝ᵥ halfPlaneYVec 0 =
      ((Finset.univ.filter fun d : ChamonData αx αy αz =>
        halfPlaneXVec 0 d = 1 ∧ halfPlaneYVec 0 d = 1).card : ZMod 2) := by
    simp only [dotProduct, halfPlaneXVec_def, halfPlaneYVec_def, halfPlaneXVecAt_apply,
      halfPlaneYVecAt_apply, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun d _ => by split_ifs <;> simp_all
  rw [hdot]
  have hpar : ∀ kz : Fin αz,
      siteParity ((0, 0, ((2 * kz.val : ℕ) : ZMod (2 * αz))) : ChamonSite αx αy αz) = 0 :=
    fun kz => by rw [siteParity_eq_coordParity]; simp [coordParity_two_mul]
  have hcard : (Finset.univ.filter fun d : ChamonData αx αy αz =>
      halfPlaneXVec 0 d = 1 ∧ halfPlaneYVec 0 d = 1).card = αz := by
    symm
    calc αz = (Finset.univ : Finset (Fin αz)).card := by simp
      _ = _ := Finset.card_bij
            (fun (kz : Fin αz) _ => ⟨(0, 0, ((2 * kz.val : ℕ) : ZMod (2 * αz))), hpar kz⟩)
            (fun kz _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simp [halfPlaneXVec_def, halfPlaneXVecAt_apply],
              by simp [halfPlaneYVec_def, halfPlaneYVecAt_apply, coordParity_two_mul]⟩)
            (fun kz₁ _ kz₂ _ h => zmod_two_mul_fin_inj 0 (by
              simpa using congrArg (fun d : ChamonData αx αy αz => d.1.2.2) h))
            (fun d hd => by
              obtain ⟨hdX, hdY⟩ := (Finset.mem_filter.mp hd).2
              simp only [halfPlaneXVec_def, halfPlaneYVec_def, halfPlaneXVecAt_apply,
                halfPlaneYVecAt_apply, baseGen_zero, sub_zero] at hdX hdY
              split_ifs at hdX with hcX
              · split_ifs at hdY with hcY
                · obtain ⟨kz, hkz⟩ :=
                    (zmod_eq_add_two_mul_fin d.1.2.2 (0 : ZMod (2 * αz))).mp
                      (by simpa using hcY.2.2)
                  exact ⟨kz, Finset.mem_univ _, Subtype.ext (by ext <;> simp [hcX.1, hcY.1, hkz])⟩
                · exact absurd hdY h10
              · exact absurd hdX h10)
  rw [hcard]

/-- Overlap parity of $Z|_{\mathcal{D}_z^{g_0}}$ and $Y|_{\mathcal{D}_y^{g_0}}$ is
$\alpha_x \bmod 2$. -/
theorem halfPlaneZVec_dotProduct_halfPlaneYVec {αx αy αz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz] :
    halfPlaneZVec (αx := αx) (αy := αy) (αz := αz) 0 ⬝ᵥ halfPlaneYVec 0 = (αx : ZMod 2) := by
  have h10 : (0 : ZMod 2) ≠ 1 := by decide
  have hdot : halfPlaneZVec (αx := αx) (αy := αy) (αz := αz) 0 ⬝ᵥ halfPlaneYVec 0 =
      ((Finset.univ.filter fun d : ChamonData αx αy αz =>
        halfPlaneZVec 0 d = 1 ∧ halfPlaneYVec 0 d = 1).card : ZMod 2) := by
    simp only [dotProduct, halfPlaneZVec_def, halfPlaneYVec_def, halfPlaneZVecAt_apply,
      halfPlaneYVecAt_apply, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun d _ => by split_ifs <;> simp_all
  rw [hdot]
  have hpar : ∀ kx : Fin αx,
      siteParity ((((2 * kx.val : ℕ) : ZMod (2 * αx)), 0, 0) : ChamonSite αx αy αz) = 0 :=
    fun kx => by rw [siteParity_eq_coordParity]; simp [coordParity_two_mul]
  have hcard : (Finset.univ.filter fun d : ChamonData αx αy αz =>
      halfPlaneZVec 0 d = 1 ∧ halfPlaneYVec 0 d = 1).card = αx := by
    symm
    calc αx = (Finset.univ : Finset (Fin αx)).card := by simp
      _ = _ := Finset.card_bij
            (fun (kx : Fin αx) _ => ⟨(((2 * kx.val : ℕ) : ZMod (2 * αx)), 0, 0), hpar kx⟩)
            (fun kx _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simp [halfPlaneZVec_def, halfPlaneZVecAt_apply],
              by simp [halfPlaneYVec_def, halfPlaneYVecAt_apply, coordParity_two_mul]⟩)
            (fun kx₁ _ kx₂ _ h => zmod_two_mul_fin_inj 0 (by
              simpa using congrArg (fun d : ChamonData αx αy αz => d.1.1) h))
            (fun d hd => by
              obtain ⟨hdZ, hdY⟩ := (Finset.mem_filter.mp hd).2
              simp only [halfPlaneZVec_def, halfPlaneYVec_def, halfPlaneZVecAt_apply,
                halfPlaneYVecAt_apply, baseGen_zero, sub_zero] at hdZ hdY
              split_ifs at hdZ with hcZ
              · split_ifs at hdY with hcY
                · obtain ⟨kx, hkx⟩ :=
                    (zmod_eq_add_two_mul_fin d.1.1 (0 : ZMod (2 * αx))).mp
                      (by simpa using hcY.2.1)
                  exact ⟨kx, Finset.mem_univ _, Subtype.ext (by ext <;> simp [hkx, hcY.1, hcZ.1])⟩
                · exact absurd hdY h10
              · exact absurd hdZ h10)
  rw [hcard]

private lemma not_both_zmod2_zero_of_coprime {a b : ℕ} (hab : Nat.Coprime a b)
    (ha : (a : ZMod 2) = 0) (hb : (b : ZMod 2) = 0) : False := by
  have hg : 2 ∣ Nat.gcd a b :=
    Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff a 2).mp ha) ((ZMod.natCast_eq_zero_iff b 2).mp hb)
  rw [hab.gcd_eq_one] at hg; omega

/-- **Valid upper bound for Theorem 3 (`thm_d_coprime`, `main.tex:473–486, 946–949`)**:
When $\alpha_x, \alpha_y, \alpha_z$ are pairwise coprime, each of the three half-plane operators
$Z|_{\mathcal{D}_z^{g_0}}$, $X|_{\mathcal{D}_x^{g_0}}$, $Y|_{\mathcal{D}_y^{g_0}}$ is a
nontrivial logical operator of weight $\alpha_x\alpha_y$, $\alpha_y\alpha_z$, and
$\alpha_z\alpha_x$ respectively, giving
$d \le \min\{\alpha_x\alpha_y, \alpha_y\alpha_z, \alpha_z\alpha_x\}$. -/
theorem theorem3_coprime_upper_bound {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (hxy : Nat.Coprime αx αy) (hyz : Nat.Coprime αy αz) (hzx : Nat.Coprime αz αx) :
    QuantumCode.stabilizerMinDist (chamonStabilizer αx αy αz) ≤
      min (αx * αy) (min (αy * αz) (αz * αx)) := by
  have hsynX : chamonSyndrome (halfPlaneXVec (αx := αx) (αy := αy) (αz := αz) 0) 0 = 0 := by
    funext s; rw [chamonSyndrome_def, halfPlaneXVec_def]
    exact symplecticPairing_stab_halfPlaneXAt (baseGen αx αy αz 0) s
  have hsynZ : chamonSyndrome 0 (halfPlaneZVec (αx := αx) (αy := αy) (αz := αz) 0) = 0 := by
    funext s; rw [chamonSyndrome_def, halfPlaneZVec_def]
    exact symplecticPairing_stab_halfPlaneZAt (baseGen αx αy αz 0) s
  have hsynY : chamonSyndrome (halfPlaneYVec (αx := αx) (αy := αy) (αz := αz) 0)
      (halfPlaneYVec 0) = 0 := chamonSyndrome_halfPlaneYVec 0
  have hspXZ : symplecticPairing (halfPlaneXVec (αx := αx) (αy := αy) (αz := αz) 0) 0
      0 (halfPlaneZVec 0) = (αy : ZMod 2) := by
    rw [symplecticPairing_def, zero_dotProduct, add_zero, halfPlaneXVec_dotProduct_halfPlaneZVec]
    simp
  have hspXY : symplecticPairing (halfPlaneXVec (αx := αx) (αy := αy) (αz := αz) 0) 0
      (halfPlaneYVec 0) (halfPlaneYVec 0) = (αz : ZMod 2) := by
    rw [symplecticPairing_def, zero_dotProduct, add_zero, halfPlaneXVec_dotProduct_halfPlaneYVec]
  have hspZY : symplecticPairing 0 (halfPlaneZVec (αx := αx) (αy := αy) (αz := αz) 0)
      (halfPlaneYVec 0) (halfPlaneYVec 0) = (αx : ZMod 2) := by
    rw [symplecticPairing_def, zero_dotProduct, zero_add, halfPlaneZVec_dotProduct_halfPlaneYVec]
  have hwtX : QuantumCode.pauliSymplecticWeight
      (halfPlaneXVec (αx := αx) (αy := αy) (αz := αz) 0) 0 = αy * αz := by
    rw [pauliSymplecticWeight_eq_card_eq_one_left, card_halfPlaneXVec]
  have hwtZ : QuantumCode.pauliSymplecticWeight
      0 (halfPlaneZVec (αx := αx) (αy := αy) (αz := αz) 0) = αx * αy := by
    rw [pauliSymplecticWeight_eq_card_eq_one_right, card_halfPlaneZVec]
  have hwtY : QuantumCode.pauliSymplecticWeight
      (halfPlaneYVec (αx := αx) (αy := αy) (αz := αz) 0) (halfPlaneYVec 0) = αz * αx :=
    card_halfPlaneYVec 0
  refine le_min ?_ (le_min ?_ ?_)
  · rw [← hwtZ]
    by_cases hy : (αy : ZMod 2) = 0
    · exact chamonStabilizerMinDist_le_of_anticomm hsynZ hsynY
        (hspZY ▸ fun hx => not_both_zmod2_zero_of_coprime hxy hx hy)
    · exact chamonStabilizerMinDist_le_of_anticomm hsynZ hsynX
        (by rw [symplecticPairing_comm, hspXZ]; exact hy)
  · rw [← hwtX]
    by_cases hy : (αy : ZMod 2) = 0
    · exact chamonStabilizerMinDist_le_of_anticomm hsynX hsynY
        (hspXY ▸ fun hz => not_both_zmod2_zero_of_coprime hyz hy hz)
    · exact chamonStabilizerMinDist_le_of_anticomm hsynX hsynZ (hspXZ ▸ hy)
  · rw [← hwtY]
    by_cases hz : (αz : ZMod 2) = 0
    · exact chamonStabilizerMinDist_le_of_anticomm hsynY hsynZ
        (by rw [symplecticPairing_comm, hspZY]; exact fun hx =>
          not_both_zmod2_zero_of_coprime hzx hz hx)
    · exact chamonStabilizerMinDist_le_of_anticomm hsynY hsynX
        (by rw [symplecticPairing_comm, hspXY]; exact hz)

/-! ### Section 3: Refutation of Theorem 3 (`thm_d_coprime`, `main.tex:473–486`) -/

private def diagChain {αx αy αz : ℕ} (p₀ step : ChamonSite αx αy αz) (L : ℕ) :
    ChamonData αx αy αz → ZMod 2 :=
  ∑ k ∈ Finset.range L, siteInd (p₀ + k • step)

private lemma diagChain_eq_head_add_tail {αx αy αz : ℕ} (p₀ step : ChamonSite αx αy αz)
    {L : ℕ} (hL : 1 ≤ L) :
    diagChain p₀ step L = siteInd p₀ + diagChain (p₀ + step) step (L - 1) := by
  cases L with
  | zero => omega
  | succ n =>
    simp only [Nat.add_sub_cancel, diagChain, Finset.sum_range_succ', zero_smul, add_zero,
      add_comm]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [add_smul, one_smul]; congr 1; abel

private lemma parity_diagChain_pt {αx αy αz : ℕ} {p₀ step : ChamonSite αx αy αz}
    (hp₀ : siteParity p₀ = 0) (hstep : siteParity step = 0) (k : ℕ) :
    siteParity (p₀ + k • step) = 0 := by
  rw [map_add, hp₀, map_nsmul, hstep, smul_zero, add_zero]

private lemma zmod2_sum_range_telescope (L : ℕ) (f : ℕ → ZMod 2) :
    (∑ k ∈ Finset.range L, (f k + f (k + 1))) = f 0 + f L := by
  induction L with
  | zero => simp [zmod2_add_self]
  | succ L ih =>
    rw [Finset.sum_range_succ, ih]
    calc f 0 + f L + (f L + f (L + 1)) = f 0 + (f L + f L) + f (L + 1) := by ring
      _ = f 0 + f (L + 1) := by rw [zmod2_add_self, add_zero]

private lemma chamonSyndrome_sum_diag {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    {ι : Type*} (S : Finset ι) (f : ι → ChamonData αx αy αz → ZMod 2)
    (s : ChamonStabSite αx αy αz) :
    chamonSyndrome (∑ i ∈ S, f i) (∑ i ∈ S, f i) s =
      ∑ i ∈ S, chamonSyndrome (f i) (f i) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [chamonSyndrome_zero]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    exact congrFun (chamonSyndrome_add (f a) (f a) (∑ i ∈ t, f i) (∑ i ∈ t, f i)) s

private lemma sum_dotProduct_left {ι κ : Type*} [Fintype ι]
    (S : Finset κ) (f : κ → ι → ZMod 2) (v : ι → ZMod 2) :
    (∑ k ∈ S, f k) ⬝ᵥ v = ∑ k ∈ S, f k ⬝ᵥ v := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_dotProduct, ih]

private lemma pauliSymplecticWeight_sum_range_le {αx αy αz : ℕ}
    [NeZero αx] [NeZero αy] [NeZero αz] (L : ℕ)
    (f g : ℕ → ChamonData αx αy αz → ZMod 2)
    (h : ∀ k, QuantumCode.pauliSymplecticWeight (f k) (g k) ≤ 1) :
    QuantumCode.pauliSymplecticWeight (∑ k ∈ Finset.range L, f k)
      (∑ k ∈ Finset.range L, g k) ≤ L :=
  (pauliSymplecticWeight_sum_le _ _ _).trans
    ((Finset.sum_le_sum fun k _ => h k).trans (by simp))

private lemma siteInd_ne_zero_eq {αx αy αz : ℕ} (p : ChamonSite αx αy αz)
    (d : ChamonData αx αy αz) (h : siteInd p d ≠ 0) : d.1 = p := by
  by_contra hne; simp [siteInd_apply, hne] at h

private lemma chamonSyndrome_diag_telescope {αx αy αz : ℕ}
    (p₀ step e₁ e₂ : ChamonSite αx αy αz) (L : ℕ) (s : ChamonStabSite αx αy αz)
    (term : ℕ → ZMod 2)
    (hterm : ∀ k, term k =
      ((if s.1 = p₀ + k • step + e₁ then 1 else 0) +
       (if s.1 = p₀ + k • step + e₂ then 1 else 0)) +
      ((if s.1 = p₀ + (k + 1) • step + e₁ then 1 else 0) +
       (if s.1 = p₀ + (k + 1) • step + e₂ then 1 else 0))) :
    (∑ k ∈ Finset.range L, term k) =
      ((if s.1 = p₀ + e₁ then 1 else 0) + (if s.1 = p₀ + e₂ then 1 else 0)) +
      ((if s.1 = p₀ + L • step + e₁ then 1 else 0) +
       (if s.1 = p₀ + L • step + e₂ then 1 else 0)) := by
  let f : ℕ → ZMod 2 := fun k =>
    (if s.1 = p₀ + k • step + e₁ then 1 else 0) + (if s.1 = p₀ + k • step + e₂ then 1 else 0)
  rw [Finset.sum_congr rfl fun k _ => hterm k, zmod2_sum_range_telescope L f]
  simp only [f, zero_smul, add_zero]

private lemma chamonSyndrome_diagX_pp {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (p₀ : ChamonSite αx αy αz) (hp₀ : siteParity p₀ = 0) (L : ℕ)
    (s : ChamonStabSite αx αy αz) :
    chamonSyndrome (diagChain p₀ (eyPlus + ezPlus) L) 0 s =
      ((if s.1 = p₀ + eyMinus then 1 else 0) + (if s.1 = p₀ + ezMinus then 1 else 0)) +
      ((if s.1 = p₀ + L • (eyPlus + ezPlus) + eyMinus then 1 else 0) +
       (if s.1 = p₀ + L • (eyPlus + ezPlus) + ezMinus then 1 else 0)) := by
  have hstep : siteParity (eyPlus + ezPlus : ChamonSite αx αy αz) = 0 := by
    rw [map_add, siteParity_eyPlus, siteParity_ezPlus]; decide
  rw [diagChain, chamonSyndrome_sum_left]
  refine chamonSyndrome_diag_telescope p₀ (eyPlus + ezPlus) eyMinus ezMinus L s _ fun k => ?_
  rw [chamonSyndrome_singleX _ (parity_diagChain_pt hp₀ hstep k),
    show p₀ + k • (eyPlus + ezPlus) + eyPlus = p₀ + (k + 1) • (eyPlus + ezPlus) + ezMinus by
      rw [add_smul, one_smul, ezMinus_eq_neg]; abel,
    show p₀ + k • (eyPlus + ezPlus) + ezPlus = p₀ + (k + 1) • (eyPlus + ezPlus) + eyMinus by
      rw [add_smul, one_smul, eyMinus_eq_neg]; abel]; ring

private lemma chamonSyndrome_diagX_pm {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (p₀ : ChamonSite αx αy αz) (hp₀ : siteParity p₀ = 0) (L : ℕ)
    (s : ChamonStabSite αx αy αz) :
    chamonSyndrome (diagChain p₀ (eyPlus + ezMinus) L) 0 s =
      ((if s.1 = p₀ + eyMinus then 1 else 0) + (if s.1 = p₀ + ezPlus then 1 else 0)) +
      ((if s.1 = p₀ + L • (eyPlus + ezMinus) + eyMinus then 1 else 0) +
       (if s.1 = p₀ + L • (eyPlus + ezMinus) + ezPlus then 1 else 0)) := by
  have hstep : siteParity (eyPlus + ezMinus : ChamonSite αx αy αz) = 0 := by
    rw [map_add, siteParity_eyPlus, siteParity_ezMinus]; decide
  rw [diagChain, chamonSyndrome_sum_left]
  refine chamonSyndrome_diag_telescope p₀ (eyPlus + ezMinus) eyMinus ezPlus L s _ fun k => ?_
  rw [chamonSyndrome_singleX _ (parity_diagChain_pt hp₀ hstep k),
    show p₀ + k • (eyPlus + ezMinus) + eyPlus = p₀ + (k + 1) • (eyPlus + ezMinus) + ezPlus by
      rw [add_smul, one_smul, ezMinus_eq_neg]; abel,
    show p₀ + k • (eyPlus + ezMinus) + ezMinus = p₀ + (k + 1) • (eyPlus + ezMinus) + eyMinus by
      rw [add_smul, one_smul, eyMinus_eq_neg]; abel]; ring

private lemma chamonSyndrome_diagY_pp {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (p₀ : ChamonSite αx αy αz) (hp₀ : siteParity p₀ = 0) (L : ℕ)
    (s : ChamonStabSite αx αy αz) :
    chamonSyndrome (diagChain p₀ (exPlus + ezPlus) L) (diagChain p₀ (exPlus + ezPlus) L) s =
      ((if s.1 = p₀ + exMinus then 1 else 0) + (if s.1 = p₀ + ezMinus then 1 else 0)) +
      ((if s.1 = p₀ + L • (exPlus + ezPlus) + exMinus then 1 else 0) +
       (if s.1 = p₀ + L • (exPlus + ezPlus) + ezMinus then 1 else 0)) := by
  have hstep : siteParity (exPlus + ezPlus : ChamonSite αx αy αz) = 0 := by
    rw [map_add, siteParity_exPlus, siteParity_ezPlus]; decide
  rw [diagChain, chamonSyndrome_sum_diag]
  refine chamonSyndrome_diag_telescope p₀ (exPlus + ezPlus) exMinus ezMinus L s _ fun k => ?_
  rw [chamonSyndrome_singleY _ (parity_diagChain_pt hp₀ hstep k),
    show p₀ + k • (exPlus + ezPlus) + exPlus = p₀ + (k + 1) • (exPlus + ezPlus) + ezMinus by
      rw [add_smul, one_smul, ezMinus_eq_neg]; abel,
    show p₀ + k • (exPlus + ezPlus) + ezPlus = p₀ + (k + 1) • (exPlus + ezPlus) + exMinus by
      rw [add_smul, one_smul, exMinus_eq_neg]; abel]; ring

private lemma chamonSyndrome_diagY_pm {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (p₀ : ChamonSite αx αy αz) (hp₀ : siteParity p₀ = 0) (L : ℕ)
    (s : ChamonStabSite αx αy αz) :
    chamonSyndrome (diagChain p₀ (exPlus + ezMinus) L) (diagChain p₀ (exPlus + ezMinus) L) s =
      ((if s.1 = p₀ + exMinus then 1 else 0) + (if s.1 = p₀ + ezPlus then 1 else 0)) +
      ((if s.1 = p₀ + L • (exPlus + ezMinus) + exMinus then 1 else 0) +
       (if s.1 = p₀ + L • (exPlus + ezMinus) + ezPlus then 1 else 0)) := by
  have hstep : siteParity (exPlus + ezMinus : ChamonSite αx αy αz) = 0 := by
    rw [map_add, siteParity_exPlus, siteParity_ezMinus]; decide
  rw [diagChain, chamonSyndrome_sum_diag]
  refine chamonSyndrome_diag_telescope p₀ (exPlus + ezMinus) exMinus ezPlus L s _ fun k => ?_
  rw [chamonSyndrome_singleY _ (parity_diagChain_pt hp₀ hstep k),
    show p₀ + k • (exPlus + ezMinus) + exPlus = p₀ + (k + 1) • (exPlus + ezMinus) + ezPlus by
      rw [add_smul, one_smul, ezMinus_eq_neg]; abel,
    show p₀ + k • (exPlus + ezMinus) + ezMinus = p₀ + (k + 1) • (exPlus + ezMinus) + exMinus by
      rw [add_smul, one_smul, exMinus_eq_neg]; abel]; ring

private lemma chamonSyndrome_diagZ_pp {αx αy αz : ℕ} [NeZero αx] [NeZero αy] [NeZero αz]
    (p₀ : ChamonSite αx αy αz) (hp₀ : siteParity p₀ = 0) (L : ℕ)
    (s : ChamonStabSite αx αy αz) :
    chamonSyndrome 0 (diagChain p₀ (exPlus + eyPlus) L) s =
      ((if s.1 = p₀ + exMinus then 1 else 0) + (if s.1 = p₀ + eyMinus then 1 else 0)) +
      ((if s.1 = p₀ + L • (exPlus + eyPlus) + exMinus then 1 else 0) +
       (if s.1 = p₀ + L • (exPlus + eyPlus) + eyMinus then 1 else 0)) := by
  have hstep : siteParity (exPlus + eyPlus : ChamonSite αx αy αz) = 0 := by
    rw [map_add, siteParity_exPlus, siteParity_eyPlus]; decide
  rw [diagChain, chamonSyndrome_sum_right]
  refine chamonSyndrome_diag_telescope p₀ (exPlus + eyPlus) exMinus eyMinus L s _ fun k => ?_
  rw [chamonSyndrome_singleZ _ (parity_diagChain_pt hp₀ hstep k),
    show p₀ + k • (exPlus + eyPlus) + exPlus = p₀ + (k + 1) • (exPlus + eyPlus) + eyMinus by
      rw [add_smul, one_smul, eyMinus_eq_neg]; abel,
    show p₀ + k • (exPlus + eyPlus) + eyPlus = p₀ + (k + 1) • (exPlus + eyPlus) + exMinus by
      rw [add_smul, one_smul, exMinus_eq_neg]; abel]; ring

/-- Symplectic $X$-component of the six-piece three-string counterexample operator on the
pairwise-coprime lattice $(m, m + 1, 2m + 1)$. -/
def coprimeCounterX (m : ℕ) : ChamonData m (m + 1) (2 * m + 1) → ZMod 2 :=
  (∑ k ∈ Finset.range (2 * m + 2), siteInd ((0, 0, 0) + k • (eyPlus + ezPlus))) +
  (∑ k ∈ Finset.range (2 * m),
      siteInd ((0, 0, ((2 * m + 2 : ℕ) : ZMod (2 * (2 * m + 1)))) + k • (exPlus + ezPlus))) +
  (∑ k ∈ Finset.range (2 * m + 2), siteInd ((0, 0, 2) + k • (eyPlus + ezMinus))) +
  (∑ k ∈ Finset.range (2 * m),
      siteInd ((0, 0, ((2 * m + 2 : ℕ) : ZMod (2 * (2 * m + 1)))) + k • (exPlus + ezMinus))) +
  siteInd (-1, 0, 1) + siteInd (0, -1, 1)

/-- Symplectic $Z$-component of the six-piece three-string counterexample operator on the
pairwise-coprime lattice $(m, m + 1, 2m + 1)$. -/
def coprimeCounterZ (m : ℕ) : ChamonData m (m + 1) (2 * m + 1) → ZMod 2 :=
  (∑ k ∈ Finset.range (2 * m),
      siteInd ((0, 0, ((2 * m + 2 : ℕ) : ZMod (2 * (2 * m + 1)))) + k • (exPlus + ezPlus))) +
  (∑ k ∈ Finset.range (2 * m),
      siteInd ((0, 0, ((2 * m + 2 : ℕ) : ZMod (2 * (2 * m + 1)))) + k • (exPlus + ezMinus))) +
  siteInd (0, -1, 1) +
  (∑ k ∈ Finset.range (2 * m + 1), siteInd ((0, 1, 1) + k • (exPlus + eyPlus)))

theorem coprimeCounterX_def (m : ℕ) :
    coprimeCounterX m =
      (∑ k ∈ Finset.range (2 * m + 2), siteInd ((0, 0, 0) + k • (eyPlus + ezPlus))) +
      (∑ k ∈ Finset.range (2 * m),
          siteInd ((0, 0, ((2 * m + 2 : ℕ) : ZMod (2 * (2 * m + 1)))) + k • (exPlus + ezPlus))) +
      (∑ k ∈ Finset.range (2 * m + 2), siteInd ((0, 0, 2) + k • (eyPlus + ezMinus))) +
      (∑ k ∈ Finset.range (2 * m),
          siteInd ((0, 0, ((2 * m + 2 : ℕ) : ZMod (2 * (2 * m + 1)))) + k • (exPlus + ezMinus))) +
      siteInd (-1, 0, 1) + siteInd (0, -1, 1) := by rfl

theorem coprimeCounterZ_def (m : ℕ) :
    coprimeCounterZ m =
      (∑ k ∈ Finset.range (2 * m),
          siteInd ((0, 0, ((2 * m + 2 : ℕ) : ZMod (2 * (2 * m + 1)))) + k • (exPlus + ezPlus))) +
      (∑ k ∈ Finset.range (2 * m),
          siteInd ((0, 0, ((2 * m + 2 : ℕ) : ZMod (2 * (2 * m + 1)))) + k • (exPlus + ezMinus))) +
      siteInd (0, -1, 1) +
      (∑ k ∈ Finset.range (2 * m + 1), siteInd ((0, 1, 1) + k • (exPlus + eyPlus))) := by rfl

private lemma coprimeCounter_parities (m : ℕ) :
    siteParity ((0, 0, 0) : ChamonSite m (m + 1) (2 * m + 1)) = 0 ∧
    siteParity ((0, 0, ((2 * m + 2 : ℕ) : ZMod (2 * (2 * m + 1)))) :
      ChamonSite m (m + 1) (2 * m + 1)) = 0 ∧
    siteParity ((0, 0, 2) : ChamonSite m (m + 1) (2 * m + 1)) = 0 ∧
    siteParity ((-1, 0, 1) : ChamonSite m (m + 1) (2 * m + 1)) = 0 ∧
    siteParity ((0, -1, 1) : ChamonSite m (m + 1) (2 * m + 1)) = 0 ∧
    siteParity ((0, 1, 1) : ChamonSite m (m + 1) (2 * m + 1)) = 0 := by
  refine ⟨by rw [siteParity_eq_coordParity]; simp, ?_,
    by rw [siteParity_eq_coordParity]; simp [coordParity_ofNat_two], ?_, ?_, ?_⟩
  · rw [siteParity_eq_coordParity]
    simp only [coordParity_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      coordParity_add, coordParity_two_mul, coordParity_ofNat_two, add_zero]
  · rw [siteParity_eq_coordParity]
    simp only [coordParity_neg, coordParity_one, coordParity_zero, add_zero]; decide
  · rw [siteParity_eq_coordParity]
    simp only [coordParity_zero, coordParity_neg, coordParity_one, zero_add]; decide
  · rw [siteParity_eq_coordParity]
    simp only [coordParity_zero, coordParity_one, zero_add]; decide

private lemma coprimeCounter_endpoints (m : ℕ) :
    let q : ChamonSite m (m + 1) (2 * m + 1) :=
      (0, 0, ((2 * m + 2 : ℕ) : ZMod (2 * (2 * m + 1))))
    ((0, 0, 0) : ChamonSite m (m + 1) (2 * m + 1)) + (2 * m + 2) • (eyPlus + ezPlus) = q ∧
    q + (2 * m) • (exPlus + ezPlus) = (0, 0, 0) ∧
    ((0, 0, 2) : ChamonSite m (m + 1) (2 * m + 1)) + (2 * m + 2) • (eyPlus + ezMinus) = q ∧
    q + (2 * m) • (exPlus + ezMinus) = (0, 0, 2) ∧
    ((0, 1, 1) : ChamonSite m (m + 1) (2 * m + 1)) + (2 * m + 1) • (exPlus + eyPlus) =
      (1, 0, 1) := by
  intro q
  have hx2m : ((2 * m : ℕ) : ZMod (2 * m)) = 0 := ZMod.natCast_self (2 * m)
  have hy2m2 : ((2 * m + 2 : ℕ) : ZMod (2 * (m + 1))) = 0 := by
    rw [show 2 * m + 2 = 2 * (m + 1) by ring]; exact ZMod.natCast_self _
  have hz4m2 : ((4 * m + 2 : ℕ) : ZMod (2 * (2 * m + 1))) = 0 := by
    rw [show 4 * m + 2 = 2 * (2 * m + 1) by ring]; exact ZMod.natCast_self _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [nsmul_chamonSite, eyPlus_def, ezPlus_def]; ext <;> simp [q]
  · rw [nsmul_chamonSite, exPlus_def, ezPlus_def]
    ext
    · simp only [q, Prod.fst_add, zero_add, add_zero, mul_one]; exact hx2m
    · simp [q]
    · simp only [q, Prod.snd_add, Prod.fst_add, zero_add, mul_one]
      rw [← Nat.cast_add, show 2 * m + 2 + 2 * m = 4 * m + 2 by ring, hz4m2]
  · rw [nsmul_chamonSite, eyPlus_def, ezMinus_def]
    ext
    · simp [q]
    · simp only [q, Prod.snd_add, Prod.fst_add, zero_add, add_zero, mul_one]; exact hy2m2
    · simp only [q, Prod.snd_add, zero_add, mul_neg, mul_one]
      have h0 : ((2 * m + 2 : ℕ) : ZMod (2 * (2 * m + 1))) +
          ((2 * m + 2 : ℕ) : ZMod (2 * (2 * m + 1))) - 2 = 0 := by
        have hcast : ((2 * m + 2 : ℕ) : ZMod (2 * (2 * m + 1))) +
            ((2 * m + 2 : ℕ) : ZMod (2 * (2 * m + 1))) =
            ((4 * m + 2 : ℕ) : ZMod (2 * (2 * m + 1))) + 2 := by push_cast; ring
        rw [hcast, hz4m2]; ring
      linear_combination -h0
  · rw [nsmul_chamonSite, exPlus_def, ezMinus_def]
    ext
    · simp only [q, Prod.fst_add, zero_add, add_zero, mul_one]; exact hx2m
    · simp [q]
    · simp only [q, Prod.snd_add, zero_add, mul_neg, mul_one]; push_cast; ring
  · rw [nsmul_chamonSite, exPlus_def, eyPlus_def]
    ext
    · simp only [Prod.fst_add, zero_add, add_zero, mul_one, Nat.cast_add, hx2m, Nat.cast_one]
    · simp only [Prod.snd_add, Prod.fst_add, zero_add, mul_one]
      have h1 : (1 : ZMod (2 * (m + 1))) = ((1 : ℕ) : ZMod (2 * (m + 1))) := by simp
      rw [h1, ← Nat.cast_add, show 1 + (2 * m + 1) = 2 * m + 2 by ring, hy2m2]
    · simp

/-- The six-piece counterexample operator commutes with every Chamon stabilizer generator. -/
theorem chamonSyndrome_coprimeCounterOp (m : ℕ) [NeZero m] :
    chamonSyndrome (coprimeCounterX m) (coprimeCounterZ m) = 0 := by
  let q : ChamonSite m (m + 1) (2 * m + 1) :=
    (0, 0, ((2 * m + 2 : ℕ) : ZMod (2 * (2 * m + 1))))
  set p1 := diagChain ((0, 0, 0) : ChamonSite m (m + 1) (2 * m + 1)) (eyPlus + ezPlus) (2 * m + 2)
  set p2 := diagChain q (exPlus + ezPlus) (2 * m)
  set p3 := diagChain ((0, 0, 2) : ChamonSite m (m + 1) (2 * m + 1)) (eyPlus + ezMinus) (2 * m + 2)
  set p4 := diagChain q (exPlus + ezMinus) (2 * m)
  set p5x := siteInd ((-1, 0, 1) : ChamonSite m (m + 1) (2 * m + 1))
  set p5y := siteInd ((0, -1, 1) : ChamonSite m (m + 1) (2 * m + 1))
  set p6 := diagChain ((0, 1, 1) : ChamonSite m (m + 1) (2 * m + 1)) (exPlus + eyPlus) (2 * m + 1)
  have hX : coprimeCounterX m = p1 + (p2 + (p3 + (p4 + (p5x + (p5y + 0))))) := by
    change p1 + p2 + p3 + p4 + p5x + p5y = _; abel
  have hZ : coprimeCounterZ m = 0 + (p2 + (0 + (p4 + (0 + (p5y + p6))))) := by
    change p2 + p4 + p5y + p6 = _; abel
  obtain ⟨hp0, hpq, hp2, hp5x, hp5y, hp6⟩ := coprimeCounter_parities m
  obtain ⟨he1, he2, he3, he4, he6⟩ := coprimeCounter_endpoints m
  funext s
  rw [hX, hZ]
  simp only [chamonSyndrome_add, Pi.add_apply]
  rw [chamonSyndrome_diagX_pp _ hp0 _ s, chamonSyndrome_diagY_pp _ hpq _ s,
    chamonSyndrome_diagX_pm _ hp2 _ s, chamonSyndrome_diagY_pm _ hpq _ s,
    chamonSyndrome_singleX _ hp5x s, chamonSyndrome_singleY _ hp5y s,
    chamonSyndrome_diagZ_pp _ hp6 _ s, he1, he2, he3, he4, he6]
  have hq1 : ((0, 0, 0) : ChamonSite m (m + 1) (2 * m + 1)) + eyMinus = (0, -1, 1) + ezMinus := by
    rw [eyMinus_def, ezMinus_def]; ext <;> simp
  have hq2 : ((0, 0, 0) : ChamonSite m (m + 1) (2 * m + 1)) + exMinus = (-1, 0, 1) + ezMinus := by
    rw [exMinus_def, ezMinus_def]; ext <;> simp
  have hq3 : ((0, 0, 2) : ChamonSite m (m + 1) (2 * m + 1)) + eyMinus = (0, -1, 1) + ezPlus := by
    rw [eyMinus_def, ezPlus_def]; ext <;> simp; ring
  have hq4 : ((0, 0, 2) : ChamonSite m (m + 1) (2 * m + 1)) + exMinus = (-1, 0, 1) + ezPlus := by
    rw [exMinus_def, ezPlus_def]; ext <;> simp; ring
  have hq5 : ((-1, 0, 1) : ChamonSite m (m + 1) (2 * m + 1)) + eyMinus = (0, -1, 1) + exMinus := by
    rw [eyMinus_def, exMinus_def]; ext <;> simp
  have hq6 : ((-1, 0, 1) : ChamonSite m (m + 1) (2 * m + 1)) + eyPlus = (0, 1, 1) + exMinus := by
    rw [eyPlus_def, exMinus_def]; ext <;> simp
  have hq7 : ((0, -1, 1) : ChamonSite m (m + 1) (2 * m + 1)) + exPlus = (1, 0, 1) + eyMinus := by
    rw [exPlus_def, eyMinus_def]; ext <;> simp
  have hq8 : ((0, 1, 1) : ChamonSite m (m + 1) (2 * m + 1)) + eyMinus = (1, 0, 1) + exMinus := by
    rw [eyMinus_def, exMinus_def]; ext <;> simp
  rw [hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8]; ring_nf; simp only [zmod2_mul_two, add_zero]; rfl

private lemma halfPlaneZVec2_eq_zero_of_x_even {αx αy αz : ℕ}
    (p : ChamonSite αx αy αz) (hp : siteParity p = 0) (hx : coordParity p.1 = 0) :
    halfPlaneZVec 2 ⟨p, hp⟩ = 0 := by
  simp only [halfPlaneZVec_def, halfPlaneZVecAt_apply, baseGen_two, coordParity_zero]
  split_ifs with h
  · exfalso; rw [siteParity_eq_coordParity, hx, h.2, h.1, coordParity_one] at hp
    exact absurd hp (by decide)
  · rfl

private lemma halfPlaneZVec2_eq_zero_of_z_ne_one {αx αy αz : ℕ}
    (p : ChamonSite αx αy αz) (hp : siteParity p = 0) (hz : p.2.2 ≠ 1) :
    halfPlaneZVec 2 ⟨p, hp⟩ = 0 := by
  simp only [halfPlaneZVec_def, halfPlaneZVecAt_apply, baseGen_two]; simp [hz]

/-- The six-piece counterexample operator anticommutes with the half-plane operator
$Z|_{\mathcal{D}_z^{g_2}}$, proving it is a nontrivial logical operator. -/
theorem symplecticPairing_coprimeCounterOp_halfPlaneZ2 (m : ℕ) [NeZero m] :
    symplecticPairing (coprimeCounterX m) (coprimeCounterZ m)
      0 (halfPlaneZVec (αx := m) (αy := m + 1) (αz := 2 * m + 1) 2) = 1 := by
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  rw [symplecticPairing_def, dotProduct_zero, add_zero, coprimeCounterX_def]
  simp only [add_dotProduct, sum_dotProduct_left]
  obtain ⟨hp0, hpq, hp2, hp5x, hp5y, _⟩ := coprimeCounter_parities m
  have hstep1 : siteParity (eyPlus + ezPlus : ChamonSite m (m + 1) (2 * m + 1)) = 0 := by
    rw [map_add, siteParity_eyPlus, siteParity_ezPlus]; decide
  have hstep2 : siteParity (exPlus + ezPlus : ChamonSite m (m + 1) (2 * m + 1)) = 0 := by
    rw [map_add, siteParity_exPlus, siteParity_ezPlus]; decide
  have hstep3 : siteParity (eyPlus + ezMinus : ChamonSite m (m + 1) (2 * m + 1)) = 0 := by
    rw [map_add, siteParity_eyPlus, siteParity_ezMinus]; decide
  have hstep4 : siteParity (exPlus + ezMinus : ChamonSite m (m + 1) (2 * m + 1)) = 0 := by
    rw [map_add, siteParity_exPlus, siteParity_ezMinus]; decide
  have h1val : (1 : ZMod (2 * (2 * m + 1))).val = 1 := by
    have h1 : (1 : ZMod (2 * (2 * m + 1))) = ((1 : ℕ) : ZMod (2 * (2 * m + 1))) := by simp
    rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have h1 : ∑ k ∈ Finset.range (2 * m + 2),
      siteInd (((0, 0, 0) : ChamonSite m (m + 1) (2 * m + 1)) + k • (eyPlus + ezPlus)) ⬝ᵥ
        halfPlaneZVec 2 = 0 := Finset.sum_eq_zero fun k _ => by
    rw [siteInd_dotProduct _ (parity_diagChain_pt hp0 hstep1 k)]
    refine halfPlaneZVec2_eq_zero_of_x_even _ _ ?_
    rw [nsmul_chamonSite, eyPlus_def, ezPlus_def]; simp
  have h3 : ∑ k ∈ Finset.range (2 * m + 2),
      siteInd (((0, 0, 2) : ChamonSite m (m + 1) (2 * m + 1)) + k • (eyPlus + ezMinus)) ⬝ᵥ
        halfPlaneZVec 2 = 0 := Finset.sum_eq_zero fun k _ => by
    rw [siteInd_dotProduct _ (parity_diagChain_pt hp2 hstep3 k)]
    refine halfPlaneZVec2_eq_zero_of_x_even _ _ ?_
    rw [nsmul_chamonSite, eyPlus_def, ezMinus_def]; simp
  have h2 : ∑ k ∈ Finset.range (2 * m),
      siteInd (((0, 0, ((2 * m + 2 : ℕ) : ZMod (2 * (2 * m + 1)))) :
        ChamonSite m (m + 1) (2 * m + 1)) + k • (exPlus + ezPlus)) ⬝ᵥ
        halfPlaneZVec 2 = 0 := Finset.sum_eq_zero fun k hk => by
    have hk' : k < 2 * m := Finset.mem_range.mp hk
    rw [siteInd_dotProduct _ (parity_diagChain_pt hpq hstep2 k)]
    refine halfPlaneZVec2_eq_zero_of_z_ne_one _ _ fun heq => ?_
    rw [nsmul_chamonSite, exPlus_def, ezPlus_def] at heq
    have hz : ((2 * m + 2 + k : ℕ) : ZMod (2 * (2 * m + 1))) = 1 := by
      simpa [Nat.cast_add] using heq
    have hv := congrArg ZMod.val hz
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), h1val] at hv; omega
  have h4 : ∑ k ∈ Finset.range (2 * m),
      siteInd (((0, 0, ((2 * m + 2 : ℕ) : ZMod (2 * (2 * m + 1)))) :
        ChamonSite m (m + 1) (2 * m + 1)) + k • (exPlus + ezMinus)) ⬝ᵥ
        halfPlaneZVec 2 = 0 := Finset.sum_eq_zero fun k hk => by
    have hk' : k < 2 * m := Finset.mem_range.mp hk
    rw [siteInd_dotProduct _ (parity_diagChain_pt hpq hstep4 k)]
    refine halfPlaneZVec2_eq_zero_of_z_ne_one _ _ fun heq => ?_
    rw [nsmul_chamonSite, exPlus_def, ezMinus_def] at heq
    have hz : ((2 * m + 2 - k : ℕ) : ZMod (2 * (2 * m + 1))) = 1 := by
      rw [Nat.cast_sub (by omega)]; simpa [sub_eq_add_neg] using heq
    have hv := congrArg ZMod.val hz
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), h1val] at hv; omega
  have h5x : siteInd ((-1, 0, 1) : ChamonSite m (m + 1) (2 * m + 1)) ⬝ᵥ halfPlaneZVec 2 = 1 := by
    rw [siteInd_dotProduct _ hp5x]; simp [halfPlaneZVec_def, halfPlaneZVecAt_apply]
  have h5y : siteInd ((0, -1, 1) : ChamonSite m (m + 1) (2 * m + 1)) ⬝ᵥ halfPlaneZVec 2 = 0 := by
    rw [siteInd_dotProduct _ hp5y]; exact halfPlaneZVec2_eq_zero_of_x_even _ hp5y (by simp)
  rw [h1, h2, h3, h4, h5x, h5y]; simp

/-- Weight bound for the six-piece counterexample operator: after canceling the common $k = 0$
qubit $(0, 0, 2m + 2)$ of the two $Y$-strings, the Pauli weight is at most $10m + 5$. -/
theorem pauliSymplecticWeight_coprimeCounterOp_le (m : ℕ) [NeZero m] (hm : 1 ≤ m) :
    QuantumCode.pauliSymplecticWeight (coprimeCounterX m) (coprimeCounterZ m) ≤ 10 * m + 5 := by
  set q : ChamonSite m (m + 1) (2 * m + 1) :=
    (0, 0, ((2 * m + 2 : ℕ) : ZMod (2 * (2 * m + 1))))
  set p1 := diagChain ((0, 0, 0) : ChamonSite m (m + 1) (2 * m + 1)) (eyPlus + ezPlus) (2 * m + 2)
  set p2' := diagChain (q + (exPlus + ezPlus)) (exPlus + ezPlus) (2 * m - 1)
  set p3 := diagChain ((0, 0, 2) : ChamonSite m (m + 1) (2 * m + 1)) (eyPlus + ezMinus) (2 * m + 2)
  set p4' := diagChain (q + (exPlus + ezMinus)) (exPlus + ezMinus) (2 * m - 1)
  set p5x := siteInd ((-1, 0, 1) : ChamonSite m (m + 1) (2 * m + 1))
  set p5y := siteInd ((0, -1, 1) : ChamonSite m (m + 1) (2 * m + 1))
  set p6 := diagChain ((0, 1, 1) : ChamonSite m (m + 1) (2 * m + 1)) (exPlus + eyPlus) (2 * m + 1)
  have hcancel :
      diagChain q (exPlus + ezPlus) (2 * m) + diagChain q (exPlus + ezMinus) (2 * m) =
        p2' + p4' := by
    rw [diagChain_eq_head_add_tail q (exPlus + ezPlus) (by omega),
      diagChain_eq_head_add_tail q (exPlus + ezMinus) (by omega)]
    funext d; simp only [Pi.add_apply, p2', p4']
    have hself := zmod2_add_self (siteInd q d)
    linear_combination hself
  have hX : coprimeCounterX m = p1 + p3 + p5x + p2' + p4' + p5y + 0 := by
    rw [coprimeCounterX_def]
    change p1 + diagChain q (exPlus + ezPlus) (2 * m) + p3 +
        diagChain q (exPlus + ezMinus) (2 * m) + p5x + p5y = _
    linear_combination hcancel
  have hZ : coprimeCounterZ m = 0 + 0 + 0 + p2' + p4' + p5y + p6 := by
    rw [coprimeCounterZ_def]
    change diagChain q (exPlus + ezPlus) (2 * m) +
        diagChain q (exPlus + ezMinus) (2 * m) + p5y + p6 = _
    linear_combination hcancel
  rw [hX, hZ]
  have hwtX : ∀ (p₀ step : ChamonSite m (m + 1) (2 * m + 1)) (L : ℕ),
      QuantumCode.pauliSymplecticWeight (diagChain p₀ step L) 0 ≤ L := fun p₀ step L => by
    have h0 : (0 : ChamonData m (m + 1) (2 * m + 1) → ZMod 2) = ∑ _ ∈ Finset.range L, 0 := by simp
    rw [diagChain, h0]
    exact pauliSymplecticWeight_sum_range_le L _ _ fun k =>
      pauliSymplecticWeight_siteInd_le _ _ _ fun d hd =>
        siteInd_ne_zero_eq _ d (hd.resolve_right (by simp))
  have hwtY : ∀ (p₀ step : ChamonSite m (m + 1) (2 * m + 1)) (L : ℕ),
      QuantumCode.pauliSymplecticWeight (diagChain p₀ step L) (diagChain p₀ step L) ≤ L :=
    fun p₀ step L => pauliSymplecticWeight_sum_range_le L _ _ fun k =>
      pauliSymplecticWeight_siteInd_le _ _ _ fun d hd => siteInd_ne_zero_eq _ d (hd.elim id id)
  have hwtZ : ∀ (p₀ step : ChamonSite m (m + 1) (2 * m + 1)) (L : ℕ),
      QuantumCode.pauliSymplecticWeight 0 (diagChain p₀ step L) ≤ L := fun p₀ step L => by
    have h0 : (0 : ChamonData m (m + 1) (2 * m + 1) → ZMod 2) = ∑ _ ∈ Finset.range L, 0 := by simp
    rw [diagChain, h0]
    exact pauliSymplecticWeight_sum_range_le L _ _ fun k =>
      pauliSymplecticWeight_siteInd_le _ _ _ fun d hd =>
        siteInd_ne_zero_eq _ d (hd.resolve_left (by simp))
  have hw1 : QuantumCode.pauliSymplecticWeight p1 0 ≤ 2 * m + 2 := hwtX _ _ _
  have hw3 : QuantumCode.pauliSymplecticWeight p3 0 ≤ 2 * m + 2 := hwtX _ _ _
  have hw5x : QuantumCode.pauliSymplecticWeight p5x 0 ≤ 1 :=
    pauliSymplecticWeight_siteInd_le _ _ _ fun d hd =>
      siteInd_ne_zero_eq _ d (hd.resolve_right (by simp))
  have hw2' : QuantumCode.pauliSymplecticWeight p2' p2' ≤ 2 * m - 1 := hwtY _ _ _
  have hw4' : QuantumCode.pauliSymplecticWeight p4' p4' ≤ 2 * m - 1 := hwtY _ _ _
  have hw5y : QuantumCode.pauliSymplecticWeight p5y p5y ≤ 1 :=
    pauliSymplecticWeight_siteInd_le _ _ _ fun d hd => siteInd_ne_zero_eq _ d (hd.elim id id)
  have hw6 : QuantumCode.pauliSymplecticWeight 0 p6 ≤ 2 * m + 1 := hwtZ _ _ _
  have hle1 := pauliSymplecticWeight_add_le (p1 + p3 + p5x + p2' + p4' + p5y)
    (0 + 0 + 0 + p2' + p4' + p5y) 0 p6
  have hle2 := pauliSymplecticWeight_add_le (p1 + p3 + p5x + p2' + p4')
    (0 + 0 + 0 + p2' + p4') p5y p5y
  have hle3 := pauliSymplecticWeight_add_le (p1 + p3 + p5x + p2') (0 + 0 + 0 + p2') p4' p4'
  have hle4 := pauliSymplecticWeight_add_le (p1 + p3 + p5x) (0 + 0 + 0) p2' p2'
  have hle5 := pauliSymplecticWeight_add_le (p1 + p3) (0 + 0) p5x 0
  have hle6 := pauliSymplecticWeight_add_le p1 0 p3 0
  omega

private lemma coprime_m_succ (m : ℕ) : Nat.Coprime m (m + 1) := by simp

private lemma coprime_succ_two_mul_succ (m : ℕ) : Nat.Coprime (m + 1) (2 * m + 1) := by
  rw [show 2 * m + 1 = m + (m + 1) by ring, Nat.coprime_add_self_right]
  exact (coprime_m_succ m).symm

private lemma coprime_two_mul_succ_m (m : ℕ) : Nat.Coprime (2 * m + 1) m := by
  rw [show 2 * m + 1 = 1 + 2 * m by ring, Nat.coprime_add_mul_right_left]
  exact Nat.coprime_one_left m

/-- **Infinite counterexample family to Theorem 3 (`thm_d_coprime`)**: for every $m \ge 10$,
$(\alpha_x, \alpha_y, \alpha_z) = (m, m + 1, 2m + 1)$ is pairwise coprime with
$1 < \alpha_x, \alpha_y, \alpha_z$, yet the Chamon code distance satisfies
$d \le 10m + 5 < m(m + 1) = \min\{\alpha_x\alpha_y, \alpha_y\alpha_z, \alpha_z\alpha_x\}$. -/
theorem theorem3_coprime_counterexample_family (m : ℕ) [NeZero m] (hm : 10 ≤ m) :
    Nat.Coprime m (m + 1) ∧ Nat.Coprime (m + 1) (2 * m + 1) ∧ Nat.Coprime (2 * m + 1) m ∧
    QuantumCode.stabilizerMinDist (chamonStabilizer m (m + 1) (2 * m + 1)) ≤ 10 * m + 5 ∧
    QuantumCode.stabilizerMinDist (chamonStabilizer m (m + 1) (2 * m + 1)) <
      min (m * (m + 1)) (min ((m + 1) * (2 * m + 1)) ((2 * m + 1) * m)) := by
  have hsynZ2 : chamonSyndrome 0
      (halfPlaneZVec (αx := m) (αy := m + 1) (αz := 2 * m + 1) 2) = 0 := by
    funext s; rw [chamonSyndrome_def, halfPlaneZVec_def]
    exact symplecticPairing_stab_halfPlaneZAt (baseGen m (m + 1) (2 * m + 1) 2) s
  have hd_le : QuantumCode.stabilizerMinDist (chamonStabilizer m (m + 1) (2 * m + 1)) ≤
      10 * m + 5 :=
    (chamonStabilizerMinDist_le_of_anticomm
      (chamonSyndrome_coprimeCounterOp m) hsynZ2
      (by rw [symplecticPairing_coprimeCounterOp_halfPlaneZ2]; decide)).trans
      (pauliSymplecticWeight_coprimeCounterOp_le m (by omega))
  refine ⟨coprime_m_succ m, coprime_succ_two_mul_succ m, coprime_two_mul_succ_m m, hd_le, ?_⟩
  exact lt_of_le_of_lt hd_le
    (lt_min (by nlinarith) (lt_min (by nlinarith) (by nlinarith)))

/-- Concrete counterexample at $(\alpha_x, \alpha_y, \alpha_z) = (10, 11, 21)$:
pairwise coprime with $d \le 105 < 110 = \min\{10 \cdot 11, 11 \cdot 21, 21 \cdot 10\}$. -/
theorem theorem3_coprime_counterexample_10_11_21 :
    Nat.Coprime 10 11 ∧ Nat.Coprime 11 21 ∧ Nat.Coprime 21 10 ∧
    QuantumCode.stabilizerMinDist (chamonStabilizer 10 11 21) ≤ 105 ∧
    QuantumCode.stabilizerMinDist (chamonStabilizer 10 11 21) <
      min (10 * 11) (min (11 * 21) (21 * 10)) := by
  simpa using theorem3_coprime_counterexample_family 10 (le_refl 10)

/-- **Disproof of Theorem 3 (`thm_d_coprime`, `main.tex:473–486`)**:
Even with all Remark 1 non-degeneracy hypotheses $1 < \alpha_x, \alpha_y, \alpha_z$ and pairwise
coprimality intact, the claimed equality
$d = \min\{\alpha_x\alpha_y, \alpha_y\alpha_z, \alpha_z\alpha_x\}$ is false. -/
theorem theorem3_coprime_disproof :
    ¬ ∀ (αx αy αz : ℕ) [NeZero αx] [NeZero αy] [NeZero αz],
      1 < αx → 1 < αy → 1 < αz →
      Nat.Coprime αx αy → Nat.Coprime αy αz → Nat.Coprime αz αx →
      QuantumCode.stabilizerMinDist (chamonStabilizer αx αy αz) =
        min (αx * αy) (min (αy * αz) (αz * αx)) := by
  intro hall
  obtain ⟨h1011, h1121, h2110, _, hlt⟩ := theorem3_coprime_counterexample_10_11_21
  have heq := hall 10 11 21 (by omega) (by omega) (by omega) h1011 h1121 h2110
  omega

/-- Non-vacuity witness for the standing Remark 1 and pairwise-coprimality hypotheses of
Theorem 3. -/
theorem theorem3_coprime_hypotheses_nonvacuous :
    ∃ (αx αy αz : ℕ), 1 < αx ∧ 1 < αy ∧ 1 < αz ∧
      Nat.Coprime αx αy ∧ Nat.Coprime αy αz ∧ Nat.Coprime αz αx :=
  ⟨10, 11, 21, by omega, by omega, by omega, by decide, by decide, by decide⟩

end

end Papers.arxiv_2303_05267
