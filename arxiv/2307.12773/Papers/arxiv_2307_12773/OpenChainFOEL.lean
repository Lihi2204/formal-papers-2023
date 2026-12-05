module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Heson, Shannon Starr, Jacob Thornton,
   "Violation of Ferromagnetic Ordering of Energy Levels in Spin Rings for the Singlet",
   arXiv:2307.12773 (v1), https://arxiv.org/abs/2307.12773. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12773.Spectrum
public import Papers.arxiv_2307_12773.TemperleyLiebAction
import Mathlib.Data.Finset.Sort

/-!
# Ferromagnetic Ordering of Energy Levels for the Open Spin Chain

This module proves the ferromagnetic ordering of energy levels (FOEL) theorem for the open-chain
ferromagnetic Heisenberg Hamiltonian $H^{\mathrm{FM}}(C_L)$ (Section 2, Proposition [NSSfoel],
lines 361–369 and lines 384–390 of Heson, Starr, and Thornton, `arXiv:2307.12773v1`; originally
Nachtergaele–Spitzer–Starr 2004).

The proof combines the Perron–Frobenius irreducibility of `openChainShiftMatrix L m` with Hulthén
half-diagram branching on $L + 1$ sites (`TauCeti.HalfDiagram.lastDefectEquiv`,
`TauCeti.HalfDiagram.lastArcEquiv`) and the $\mathrm{SU}(2)$ spin-lowering coupling to site $L$.

## Main declarations

* `Papers.arxiv_2307_12773.openChainGraph`, `graphHamiltonian_openChainGraph`,
  `graphMinEnergy_openChainGraph`: the open-chain path graph $C_L$ on `Fin L` and identification of
  its graph Hamiltonian and sector minimum energies with `openChainHamiltonian` and
  `openChainMinEnergy`.
* `Papers.arxiv_2307_12773.minEnergy_openChain_eq_sub_perron`: identification of the sector
  minimum energy with $(L + 1) - r$ for the Perron root $r$ of `openChainShiftMatrix L m`.
* `Papers.arxiv_2307_12773.openChain_ferromagnetic_ordering_half`,
  `Papers.arxiv_2307_12773.openChain_ferromagnetic_ordering`: strict ferromagnetic ordering
  $E_{\min}^{\mathrm{FM}}((k+2)/2; C_L) < E_{\min}^{\mathrm{FM}}(k/2; C_L)$ and its integer-spin
  specialization $E_{\min}^{\mathrm{FM}}(S + 1; C_L) < E_{\min}^{\mathrm{FM}}(S; C_L)$.
* `Papers.arxiv_2307_12773.openChainGraph_satisfiesFOEL`: `SatisfiesFOEL (openChainGraph L) n`
  for even $L$ and $1 \le n \le L / 2$.

## Source correspondence

* Section 2 (lines 353–369): open-chain graph $C_L$ and Proposition [NSSfoel].
* Section 2 (lines 384–390): FOEL-$n$ inequality for $C_L$.

## Formalization Notes

In `arXiv:2307.12773v1`, Section 2 (lines 367 and 386–387), the inequalities are printed with `<`
in the antiferromagnetic direction instead of the ferromagnetic ordering
$E_{\min}^{\mathrm{FM}}(S + 1; C_L) < E_{\min}^{\mathrm{FM}}(S; C_L)$; this module proves the
ferromagnetic direction matching $E_{\min}^{\mathrm{FM}}(L/2; C_L) = 0$.
-/

public section

open QuantumInformation
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2307_12773

/-! ### The open-chain path graph $C_L$ -/

section OpenChainGraph

/-- The open-chain path graph $C_L$ on `Fin L` whose edges join consecutive sites $\alpha$ and
$\alpha + 1$ with no wrap-around edge (Section 2, lines 353–355). -/
def openChainGraph (L : ℕ) : SimpleGraph (Fin L) where
  Adj α β := α.1 + 1 = β.1 ∨ β.1 + 1 = α.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun α h ↦ by omega⟩

/-- Adjacency characterization for `openChainGraph L`. -/
lemma openChainGraph_adj (L : ℕ) (α β : Fin L) :
    (openChainGraph L).Adj α β ↔ α.1 + 1 = β.1 ∨ β.1 + 1 = α.1 := by rfl

/-- Decidability of adjacency in `openChainGraph L`. -/
instance instDecidableRelOpenChainGraph (L : ℕ) : DecidableRel (openChainGraph L).Adj :=
  fun α β ↦ inferInstanceAs (Decidable (α.1 + 1 = β.1 ∨ β.1 + 1 = α.1))

/-- The graph Heisenberg Hamiltonian of `openChainGraph L` equals `openChainHamiltonian L`. -/
theorem graphHamiltonian_openChainGraph (L : ℕ) :
    graphHamiltonian (openChainGraph L) = openChainHamiltonian L := by
  rw [graphHamiltonian_def, openChainHamiltonian_def]
  refine (Finset.sum_bij
    (fun (i : Fin (L - 1)) _ ↦ s((⟨i.1, by omega⟩ : Fin L), (⟨i.1 + 1, by omega⟩ : Fin L)))
    ?_ ?_ ?_ fun _ _ ↦ rfl).symm
  · intro i _; rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, openChainGraph_adj]
    exact Or.inl rfl
  · intro i _ j _ h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext (by simpa using congrArg Fin.val h1)
    · have h1v := congrArg Fin.val h1; have h2v := congrArg Fin.val h2; dsimp at h1v h2v; omega
  · intro e he; rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ α β =>
      rw [SimpleGraph.mem_edgeSet, openChainGraph_adj] at he
      rcases he with h | h
      · exact ⟨⟨α.1, by omega⟩, Finset.mem_univ _,
          Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext rfl, Fin.ext (by simp [h])⟩)⟩
      · exact ⟨⟨β.1, by omega⟩, Finset.mem_univ _,
          Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext rfl, Fin.ext (by simp [h])⟩)⟩

/-- Sector minimum energies of `openChainGraph L` coincide with `openChainMinEnergy L`. -/
theorem graphMinEnergy_openChainGraph (L S : ℕ) :
    graphMinEnergy (openChainGraph L) S = openChainMinEnergy L S := by
  rw [graphMinEnergy_def, openChainMinEnergy_def, graphHamiltonian_openChainGraph]

end OpenChainGraph

/-! ### Perron–Frobenius characterization of open-chain sector minimum energies -/

section PerronCharacterization

private lemma mulVec_map_ofReal_apply {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (v : ι → ℝ)
    (i : ι) : (A.map (algebraMap ℝ ℂ) *ᵥ fun j ↦ (v j : ℂ)) i = ((A *ᵥ v) i : ℂ) := by
  simp [Matrix.mulVec, dotProduct]

private lemma mem_highestWeightSector_iff_inf {L m : ℕ} {ψ : QubitSpace L} :
    ψ ∈ highestWeightSector L m ↔
      ψ ∈ LinearMap.ker (totalSpinPlus L) ⊓
        LinearMap.ker (totalSpinZ L - ((m : ℂ) / 2) • LinearMap.id) := by
  rw [mem_highestWeightSector_iff, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]

private lemma hulthenHalfVec_mem_highestWeightSector {L m : ℕ} (D : TauCeti.HalfDiagram L m) :
    hulthenHalfVec D ∈ highestWeightSector L m :=
  mem_highestWeightSector_iff_inf.mpr (hulthenHalfVec_mem_highestWeight D)

private lemma highestWeightSector_ne_bot {L m : ℕ} (hm : m ≤ L) (he : Even (L + m)) :
    highestWeightSector L m ≠ ⊥ := fun hbot ↦ by
  have hmem := hulthenHalfVec_mem_highestWeightSector (canonicalHalfDiagram hm he)
  rw [hbot, Submodule.mem_bot] at hmem
  exact hulthenHalfVec_leadingBit_ne_zero (canonicalHalfDiagram hm he) (by rw [hmem]; rfl)

private lemma openChainHamiltonian_perron_eig {L m : ℕ} {r : ℝ}
    {v : TauCeti.HalfDiagram L m → ℝ} (hAv : openChainShiftMatrix L m *ᵥ v = r • v) :
    openChainHamiltonian L (∑ D : TauCeti.HalfDiagram L m, (v D : ℂ) • hulthenHalfVec D) =
      (((L + 1 : ℝ) - r : ℝ) : ℂ) •
        ∑ D : TauCeti.HalfDiagram L m, (v D : ℂ) • hulthenHalfVec D := by
  have hHv : openChainHulthenMatrix L m *ᵥ v = ((L + 1 : ℝ) - r) • v := by
    ext D; have hD := congrFun hAv D
    rw [openChainShiftMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hD
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hD ⊢; linarith
  rw [openChainHamiltonian_sum_hulthenHalfVec, Finset.smul_sum]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  rw [mulVec_map_ofReal_apply, hHv, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul]

private lemma exists_perron_right_and_left {L m : ℕ} (hm : m ≤ L) (he : Even (L + m)) :
    ∃ r : ℝ, 0 < r ∧
      (∃ v : TauCeti.HalfDiagram L m → ℝ, (∀ D, 0 < v D) ∧
        openChainShiftMatrix L m *ᵥ v = r • v) ∧
      (∃ u : TauCeti.HalfDiagram L m → ℝ, (∀ D, 0 < u D) ∧
        u ᵥ* openChainShiftMatrix L m = r • u) := by
  have hirr := openChainShiftMatrix_isIrreducible hm he
  obtain ⟨r, hr, v, hv, hAv⟩ := hirr.exists_mulVec_eq_smul
  obtain ⟨s, _, u, hu, hAu⟩ := hirr.transpose.exists_mulVec_eq_smul
  rw [Matrix.mulVec_transpose] at hAu
  have hpair := Matrix.dotProduct_mulVec u (openChainShiftMatrix L m) v
  rw [hAu, hAv, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hpair
  have : Nonempty (TauCeti.HalfDiagram L m) := ⟨canonicalHalfDiagram hm he⟩
  have huv : 0 < u ⬝ᵥ v :=
    Finset.sum_pos (fun D _ ↦ mul_pos (hu D) (hv D)) Finset.univ_nonempty
  exact ⟨r, hr, ⟨v, hv, hAv⟩, ⟨u, hu, (mul_right_cancel₀ huv.ne' hpair.symm) ▸ hAu⟩⟩

/-- For $m \le L$ with $L + m$ even, the minimum energy of $H^{\mathrm{FM}}(C_L)$ in the total-spin
sector `spinSectorHalf L m` equals $(L + 1) - r$, where $r$ is the eigenvalue of any strictly
positive eigenvector of `openChainShiftMatrix L m`. -/
theorem minEnergy_openChain_eq_sub_perron {L m : ℕ} (hm : m ≤ L) (he : Even (L + m))
    {r : ℝ} {v : TauCeti.HalfDiagram L m → ℝ} (hv : ∀ D, 0 < v D)
    (hAv : openChainShiftMatrix L m *ᵥ v = r • v) :
    minEnergy (openChainHamiltonian L) (spinSectorHalf L m) = (L + 1 : ℝ) - r := by
  have hne : highestWeightSector L m ≠ ⊥ := highestWeightSector_ne_bot hm he
  rw [minEnergy_spinSectorHalf_eq_highestWeightSector (isSymmetric_openChainHamiltonian L)
    (commutatorOp_totalSpinX_openChainHamiltonian L)
    (commutatorOp_totalSpinY_openChainHamiltonian L)
    (commutatorOp_totalSpinZ_openChainHamiltonian L) hne]
  refine le_antisymm ?_ ?_
  · set φ : QubitSpace L := ∑ D : TauCeti.HalfDiagram L m, (v D : ℂ) • hulthenHalfVec D
    have hφ_mem : φ ∈ highestWeightSector L m := Submodule.sum_mem _ fun D _ ↦
      Submodule.smul_mem _ _ (hulthenHalfVec_mem_highestWeightSector D)
    have hφ_ne : φ ≠ 0 := fun h0 ↦ (hv (canonicalHalfDiagram hm he)).ne' <|
      Complex.ofReal_eq_zero.mp <| Fintype.linearIndependent_iff.mp
        (linearIndependent_hulthenHalfVec L m) (fun D ↦ (v D : ℂ)) h0 (canonicalHalfDiagram hm he)
    exact minEnergy_le_of_eigenvector (isSymmetric_openChainHamiltonian L)
      (mapsTo_highestWeightSector_openChainHamiltonian L m) hφ_mem hφ_ne
      (openChainHamiltonian_perron_eig hAv)
  · obtain ⟨ψ, hψ_mem, hψ_norm, hψ_eig⟩ := exists_minEnergy_eigenvector
      (isSymmetric_openChainHamiltonian L) (mapsTo_highestWeightSector_openChainHamiltonian L m) hne
    set E := minEnergy (openChainHamiltonian L) (highestWeightSector L m)
    set b := hulthenHalfBasis hm he
    have hψ_inf := mem_highestWeightSector_iff_inf.mp hψ_mem
    set z : TauCeti.HalfDiagram L m → ℂ := fun D ↦ b.repr ⟨ψ, hψ_inf⟩ D
    have hψ_eq : ψ = ∑ D : TauCeti.HalfDiagram L m, z D • hulthenHalfVec D := by
      have hrepr : (∑ D : TauCeti.HalfDiagram L m, z D • b D) = ⟨ψ, hψ_inf⟩ :=
        b.sum_repr ⟨ψ, hψ_inf⟩
      simpa [b, Submodule.coe_sum] using (congrArg Subtype.val hrepr).symm
    have hz_ne : z ≠ 0 := fun hz0 ↦ by
      have hψ0 : ψ = 0 := by rw [hψ_eq]; simp [hz0]
      rw [hψ0, norm_zero] at hψ_norm; norm_num at hψ_norm
    have hHz : (openChainHulthenMatrix L m).map (algebraMap ℝ ℂ) *ᵥ z = (E : ℂ) • z := by
      have hsum : ∑ D' : TauCeti.HalfDiagram L m,
          (((openChainHulthenMatrix L m).map (algebraMap ℝ ℂ) *ᵥ z) D' - (E : ℂ) * z D') •
            hulthenHalfVec D' = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib, ← smul_smul, ← Finset.smul_sum,
          ← openChainHamiltonian_sum_hulthenHalfVec, ← hψ_eq, hψ_eig, sub_self]
      ext D'
      simpa [Pi.smul_apply, smul_eq_mul] using sub_eq_zero.mp <|
        Fintype.linearIndependent_iff.mp (linearIndependent_hulthenHalfVec L m) _ hsum D'
    have hAz : (openChainShiftMatrix L m).map (Complex.ofReal) *ᵥ z =
        (((L + 1 : ℝ) - E : ℝ) : ℂ) • z := by
      have hmap : (openChainShiftMatrix L m).map (algebraMap ℝ ℂ) =
          ((L + 1 : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) -
            (openChainHulthenMatrix L m).map (algebraMap ℝ ℂ) := by
        ext i j; rw [openChainShiftMatrix_def]; by_cases hij : i = j <;> simp [hij]
      ext D'
      have h1 : ((openChainShiftMatrix L m).map (algebraMap ℝ ℂ) *ᵥ z) D' =
          (((L + 1 : ℝ) : ℂ) - (E : ℂ)) * z D' := by
        rw [hmap, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hHz]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      simpa [Complex.coe_algebraMap, Pi.smul_apply, smul_eq_mul] using h1
    have hnorm := Matrix.norm_le_of_mulVec_le_smul (openChainShiftMatrix_nonneg L m) hv hAv.le
      hz_ne hAz
    rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
    linarith [(le_abs_self ((L + 1 : ℝ) - E)).trans hnorm]

end PerronCharacterization

/-! ### Site embeddings, truncated chain Hamiltonian, and Hulthén branching -/

section BranchingAndEmbeddings

private noncomputable def embedLast (L : ℕ) (b : Bool) : QubitSpace L →ₗ[ℂ] QubitSpace (L + 1) where
  toFun ψ := WithLp.toLp 2 fun x ↦
    if x (Fin.last L) = b then ψ.ofLp (fun i : Fin L ↦ x i.castSucc) else 0
  map_add' _ _ := by ext x; dsimp; split_ifs <;> simp
  map_smul' _ _ := by ext x; dsimp; split_ifs <;> simp

private lemma embedLast_apply {L : ℕ} (b : Bool) (ψ : QubitSpace L) (x : Fin (L + 1) → Bool) :
    (embedLast L b ψ).ofLp x =
      if x (Fin.last L) = b then ψ.ofLp (fun i : Fin L ↦ x i.castSucc) else 0 := rfl

private lemma embedLast_false_allUpKet (L : ℕ) :
    embedLast L false (allUpKet L) = allUpKet (L + 1) := by
  ext x; rw [embedLast_apply, allUpKet_apply, allUpKet_apply]
  have hiff : (x = fun _ ↦ false) ↔
      x (Fin.last L) = false ∧ (fun i : Fin L ↦ x i.castSucc) = fun _ ↦ false :=
    ⟨fun hx ↦ hx ▸ ⟨rfl, rfl⟩, fun ⟨hlast, hcast⟩ ↦ funext fun y ↦ by
      induction y using Fin.lastCases with
      | last => exact hlast
      | cast i => exact congrFun hcast i⟩
  by_cases hlast : x (Fin.last L) = false
  · simp [hlast, hiff]
  · simp [hlast, show x ≠ fun _ ↦ false from fun h ↦ hlast (congrFun h (Fin.last L))]

private lemma spinMinus_last_embedLast_false {L : ℕ} (ψ : QubitSpace L) :
    spinMinus (Fin.last L) (embedLast L false ψ) = embedLast L true ψ := by
  ext x; rw [spinMinus_apply, embedLast_apply]
  cases hx : x (Fin.last L)
  · simp [embedLast_apply, hx]
  · rw [embedLast_apply, bitFlip_same, hx]; simp only [Bool.not_true, ↓reduceIte]
    exact congrArg ψ.ofLp (funext fun i ↦ bitFlip_ne x (Fin.castSucc_ne_last i))

private lemma spinMinus_castSucc_embedLast {L : ℕ} (b : Bool) (α : Fin L) (ψ : QubitSpace L) :
    spinMinus α.castSucc (embedLast L b ψ) = embedLast L b (spinMinus α ψ) := by
  ext x; rw [spinMinus_apply, embedLast_apply, embedLast_apply, spinMinus_apply]
  have hlast : bitFlip α.castSucc x (Fin.last L) = x (Fin.last L) :=
    bitFlip_ne x (Fin.castSucc_ne_last α).symm
  have hcast : (fun i : Fin L ↦ bitFlip α.castSucc x i.castSucc) =
      bitFlip α (fun i : Fin L ↦ x i.castSucc) := funext fun i ↦ by
    by_cases hi : i = α; · subst hi; simp [bitFlip_same]
    simp [bitFlip_ne _ hi, bitFlip_ne _ ((Fin.castSucc_injective L).ne hi)]
  cases x α.castSucc <;> cases hxl : x (Fin.last L) <;> simp [hlast, hcast, hxl]

private lemma singletOp_castSucc_embedLast {L : ℕ} (b : Bool) (α β : Fin L) (ψ : QubitSpace L) :
    singletOp α.castSucc β.castSucc (embedLast L b ψ) = embedLast L b (singletOp α β ψ) := by
  simp only [singletOp_def, LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub,
    spinMinus_castSucc_embedLast]

private lemma embedLast_singletProdOp {L : ℕ} (b : Bool) (s : Finset (Fin L)) (p : Fin L → Fin L)
    (q : Fin (L + 1) → Fin (L + 1)) (hq : ∀ α ∈ s, q α.castSucc = (p α).castSucc)
    (ψ : QubitSpace L) :
    embedLast L b (singletProdOp s p ψ) =
      singletProdOp (s.image Fin.castSucc) q (embedLast L b ψ) := by
  classical
  induction s using Finset.induction_on generalizing ψ with
  | empty => simp [singletProdOp_empty]
  | insert a s ha ih =>
    have ha' : a.castSucc ∉ s.image Fin.castSucc := fun h ↦ by
      obtain ⟨c, hcs, hca⟩ := Finset.mem_image.mp h
      exact ha (Fin.castSucc_injective L hca ▸ hcs)
    rw [Finset.image_insert, singletProdOp_insert ha, singletProdOp_insert ha',
      LinearMap.comp_apply, LinearMap.comp_apply, hq a (Finset.mem_insert_self a s),
      ← singletOp_castSucc_embedLast, ih fun α hα ↦ hq α (Finset.mem_insert_of_mem hα)]

private lemma heisenbergBond_castSucc_embedLast {L : ℕ} (b : Bool) {α β : Fin L} (h : α ≠ β)
    (ψ : QubitSpace L) :
    heisenbergBond α.castSucc β.castSucc (embedLast L b ψ) =
      embedLast L b (heisenbergBond α β ψ) := by
  ext x
  rw [heisenbergBond_apply ((Fin.castSucc_injective L).ne h), embedLast_apply, embedLast_apply,
    embedLast_apply, heisenbergBond_apply h]
  have hlast : (x ∘ Equiv.swap α.castSucc β.castSucc) (Fin.last L) = x (Fin.last L) := by
    simp [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last α).symm (Fin.castSucc_ne_last β).symm]
  have hcast : (fun i : Fin L ↦ (x ∘ Equiv.swap α.castSucc β.castSucc) i.castSucc) =
      (fun i : Fin L ↦ x i.castSucc) ∘ Equiv.swap α β := funext fun i ↦ by
    by_cases hiα : i = α; · subst hiα; simp
    by_cases hiβ : i = β; · subst hiβ; simp
    simp [Equiv.swap_apply_of_ne_of_ne hiα hiβ,
      Equiv.swap_apply_of_ne_of_ne ((Fin.castSucc_injective L).ne hiα)
        ((Fin.castSucc_injective L).ne hiβ)]
  rw [hlast, hcast]; by_cases hx : x (Fin.last L) = b <;> simp [hx]

private def castBond {L : ℕ} (i : Fin (L - 1)) : Fin ((L + 1) - 1) := ⟨i.1, by omega⟩

private noncomputable def truncHamiltonian (L : ℕ) :
    QubitSpace (L + 1) →ₗ[ℂ] QubitSpace (L + 1) :=
  ∑ i : Fin (L - 1),
    heisenbergBond (⟨(castBond i).1, by omega⟩ : Fin (L + 1))
      (⟨(castBond i).1 + 1, by omega⟩ : Fin (L + 1))

private noncomputable def truncHulthenMatrix (L k : ℕ) :
    Matrix (TauCeti.HalfDiagram (L + 1) (k + 1)) (TauCeti.HalfDiagram (L + 1) (k + 1)) ℝ :=
  ∑ i : Fin (L - 1), openChainBondMatrix (castBond i)

private noncomputable def truncShiftMatrix (L k : ℕ) :
    Matrix (TauCeti.HalfDiagram (L + 1) (k + 1)) (TauCeti.HalfDiagram (L + 1) (k + 1)) ℝ :=
  ((L + 1 : ℝ)) • 1 - truncHulthenMatrix L k

private lemma truncHamiltonian_embedLast {L : ℕ} (b : Bool) (ψ : QubitSpace L) :
    truncHamiltonian L (embedLast L b ψ) = embedLast L b (openChainHamiltonian L ψ) := by
  rw [truncHamiltonian, openChainHamiltonian_def, LinearMap.sum_apply, LinearMap.sum_apply,
    map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hne : (⟨i.1, by omega⟩ : Fin L) ≠ ⟨i.1 + 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; simp at this
  exact heisenbergBond_castSucc_embedLast b hne ψ

private lemma truncHamiltonian_hulthenHalfVec {L k : ℕ} (D : TauCeti.HalfDiagram (L + 1) (k + 1)) :
    truncHamiltonian L (hulthenHalfVec D) =
      ∑ D' : TauCeti.HalfDiagram (L + 1) (k + 1),
        (truncHulthenMatrix L k D' D : ℂ) • hulthenHalfVec D' := by
  rw [truncHamiltonian, LinearMap.sum_apply, truncHulthenMatrix]
  simp_rw [heisenbergBond_hulthenHalfVec_eq_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun D' _ ↦ ?_
  rw [Matrix.sum_apply, Complex.ofReal_sum, Finset.sum_smul]

private lemma truncHamiltonian_sum_hulthenHalfVec {L k : ℕ}
    (v : TauCeti.HalfDiagram (L + 1) (k + 1) → ℂ) :
    truncHamiltonian L (∑ D : TauCeti.HalfDiagram (L + 1) (k + 1), v D • hulthenHalfVec D) =
      ∑ D' : TauCeti.HalfDiagram (L + 1) (k + 1),
        ((truncHulthenMatrix L k).map (algebraMap ℝ ℂ) *ᵥ v) D' • hulthenHalfVec D' := by
  rw [map_sum]; simp_rw [map_smul, truncHamiltonian_hulthenHalfVec, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun D' _ ↦ ?_
  rw [← Finset.sum_smul, Matrix.mulVec, dotProduct]
  congr 1; exact Finset.sum_congr rfl fun D _ ↦ by simp [mul_comm]

private def extDefect (L k : ℕ) (D : TauCeti.HalfDiagram L k) :
    TauCeti.HalfDiagram (L + 1) (k + 1) :=
  ((TauCeti.HalfDiagram.lastDefectEquiv L k).symm D).1

private def extArc (L k : ℕ) (D : TauCeti.HalfDiagram L (k + 2)) :
    TauCeti.HalfDiagram (L + 1) (k + 1) :=
  ((TauCeti.HalfDiagram.lastArcEquiv L (k + 1)).symm D).1

private def halfDiagramBranchEquiv (L k : ℕ) :
    TauCeti.HalfDiagram L k ⊕ TauCeti.HalfDiagram L (k + 2) ≃
      TauCeti.HalfDiagram (L + 1) (k + 1) :=
  (Equiv.sumCongr (TauCeti.HalfDiagram.lastDefectEquiv L k).symm
    (TauCeti.HalfDiagram.lastArcEquiv L (k + 1)).symm).trans
      (Equiv.sumCompl fun D : TauCeti.HalfDiagram (L + 1) (k + 1) ↦
        D.val (Fin.last L) = Fin.last L)

private lemma halfDiagramBranchEquiv_inl (L k : ℕ) (D : TauCeti.HalfDiagram L k) :
    halfDiagramBranchEquiv L k (Sum.inl D) = extDefect L k D := rfl

private lemma halfDiagramBranchEquiv_inr (L k : ℕ) (D : TauCeti.HalfDiagram L (k + 2)) :
    halfDiagramBranchEquiv L k (Sum.inr D) = extArc L k D := rfl

private lemma branchSymm_extDefect (L k : ℕ) (D : TauCeti.HalfDiagram L k) :
    (halfDiagramBranchEquiv L k).symm (extDefect L k D) = Sum.inl D := by
  rw [← halfDiagramBranchEquiv_inl, Equiv.symm_apply_apply]

private lemma branchSymm_extArc (L k : ℕ) (D : TauCeti.HalfDiagram L (k + 2)) :
    (halfDiagramBranchEquiv L k).symm (extArc L k D) = Sum.inr D := by
  rw [← halfDiagramBranchEquiv_inr, Equiv.symm_apply_apply]

private lemma extDefect_ne_extArc {L k : ℕ} (D₁ : TauCeti.HalfDiagram L k)
    (D₂ : TauCeti.HalfDiagram L (k + 2)) : extDefect L k D₁ ≠ extArc L k D₂ := fun h ↦ by
  have hlast := congrArg (fun E : TauCeti.HalfDiagram (L + 1) (k + 1) ↦ E.val (Fin.last L)) h
  simp only [extDefect, extArc, TauCeti.HalfDiagram.lastDefectEquiv_symm_apply_last,
    TauCeti.HalfDiagram.lastArcEquiv_symm_apply_last] at hlast
  exact Fin.castSucc_ne_last _ hlast.symm

private lemma extDefect_injective (L k : ℕ) : Function.Injective (extDefect L k) :=
  fun _ _ h ↦ (TauCeti.HalfDiagram.lastDefectEquiv L k).symm.injective (Subtype.ext h)

private lemma hulthenHalfVec_extDefect {L k : ℕ} (D : TauCeti.HalfDiagram L k) :
    hulthenHalfVec (extDefect L k D) = embedLast L false (hulthenHalfVec D) := by
  have hleft : leftEndpoints (extDefect L k D) = (leftEndpoints D).image Fin.castSucc := by
    ext x; simp only [mem_leftEndpoints, Finset.mem_image]
    induction x using Fin.lastCases with
    | last => simp [extDefect, TauCeti.HalfDiagram.lastDefectEquiv_symm_apply_last]
    | cast i =>
      simp only [extDefect, TauCeti.HalfDiagram.lastDefectEquiv_symm_apply_castSucc,
        Fin.castSucc_lt_castSucc_iff, Fin.castSucc_inj, exists_eq_right]
  rw [hulthenHalfVec_def, hulthenHalfVec_def, hleft, ← embedLast_false_allUpKet,
    embedLast_singletProdOp false _ _ (extDefect L k D).val]
  intro α _; exact TauCeti.HalfDiagram.lastDefectEquiv_symm_apply_castSucc D α

private lemma hulthenHalfVec_extArc {L k : ℕ} (D : TauCeti.HalfDiagram L (k + 2)) :
    hulthenHalfVec (extArc L k D) =
      singletOp (TauCeti.HalfDiagram.rightmostDefect D).castSucc (Fin.last L)
        (embedLast L false (hulthenHalfVec D)) := by
  set r := TauCeti.HalfDiagram.rightmostDefect D
  have hr_not : r.castSucc ∉ (leftEndpoints D).image Fin.castSucc := fun h ↦ by
    obtain ⟨α, hα, hαr⟩ := Finset.mem_image.mp h
    exact lt_irrefl _ (TauCeti.HalfDiagram.val_rightmostDefect D ▸
      Fin.castSucc_injective L hαr ▸ (mem_leftEndpoints D α).mp hα)
  have hleft : leftEndpoints (extArc L k D) =
      insert r.castSucc ((leftEndpoints D).image Fin.castSucc) := by
    ext x; simp only [mem_leftEndpoints, Finset.mem_insert, Finset.mem_image]
    induction x using Fin.lastCases with
    | last => simp [extArc, r, (Fin.castSucc_ne_last r).symm, not_lt.mpr (Fin.le_last _)]
    | cast i =>
      simp only [extArc, TauCeti.HalfDiagram.lastArcEquiv_symm_apply_castSucc,
        Fin.castSucc_inj, exists_eq_right]
      by_cases hi : i = r
      · subst hi; simp [r, Fin.castSucc_lt_last]
      · simp [r, hi, Fin.castSucc_lt_castSucc_iff]
  rw [hulthenHalfVec_def, hulthenHalfVec_def, hleft, singletProdOp_insert hr_not,
    LinearMap.comp_apply, ← embedLast_false_allUpKet,
    embedLast_singletProdOp false _ _ (extArc L k D).val]
  · simp [extArc, r]
  · intro α hα
    have hαr : α ≠ r := fun h ↦
      lt_irrefl _ (TauCeti.HalfDiagram.val_rightmostDefect D ▸ h ▸ (mem_leftEndpoints D α).mp hα)
    simp [extArc, r, hαr]

end BranchingAndEmbeddings

/-! ### Adjacent-defect pairing and Clebsch–Gordan lowering expansion -/

section DefectPairing

private noncomputable def defectEmb {L k : ℕ} (D : TauCeti.HalfDiagram L (k + 2)) :
    Fin (k + 2) ↪o Fin L :=
  (Finset.univ.filter fun α : Fin L ↦ D.val α = α).orderEmbOfFin D.2.2

private lemma defectEmb_isDefect {L k : ℕ} (D : TauCeti.HalfDiagram L (k + 2))
    (m : Fin (k + 2)) : D.val (defectEmb D m) = defectEmb D m :=
  (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ D.2.2 m)).2

private lemma defectEmb_last {L k : ℕ} (D : TauCeti.HalfDiagram L (k + 2)) :
    defectEmb D ⟨k + 1, by omega⟩ = TauCeti.HalfDiagram.rightmostDefect D := by
  refine TauCeti.HalfDiagram.eq_rightmostDefect D (defectEmb_isDefect D _) fun i hi ↦ ?_
  have hi_mem : i ∈ Set.range (defectEmb D) := by
    rw [defectEmb, Finset.range_orderEmbOfFin]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  obtain ⟨m, rfl⟩ := hi_mem
  exact (defectEmb D).monotone (Fin.le_def.mpr (by dsimp; omega))

private lemma no_defect_between_defectEmb {L k : ℕ} (D : TauCeti.HalfDiagram L (k + 2))
    (j : Fin (k + 1)) {x : Fin L} (h1 : defectEmb D ⟨j.1, by omega⟩ < x)
    (h2 : x < defectEmb D ⟨j.1 + 1, by omega⟩) (hx : D.val x = x) : False := by
  have hx_mem : x ∈ Set.range (defectEmb D) := by
    rw [defectEmb, Finset.range_orderEmbOfFin]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
  obtain ⟨m, rfl⟩ := hx_mem
  have h1' : j.1 < m.1 := (defectEmb D).lt_iff_lt.mp h1
  have h2' : m.1 < j.1 + 1 := (defectEmb D).lt_iff_lt.mp h2; omega

private noncomputable def pairAdjDefects {L k : ℕ} (D : TauCeti.HalfDiagram L (k + 2))
    (j : Fin (k + 1)) : TauCeti.HalfDiagram L k := by
  classical
  let a : Fin L := defectEmb D ⟨j.1, by omega⟩
  let b : Fin L := defectEmb D ⟨j.1 + 1, by omega⟩
  have hab : a < b := (defectEmb D).strictMono (Fin.mk_lt_mk.mpr (by omega))
  have ha : D.val a = a := defectEmb_isDefect D ⟨j.1, by omega⟩
  have hb : D.val b = b := defectEmb_isDefect D ⟨j.1 + 1, by omega⟩
  let τ : Equiv.Perm (Fin L) := D.val * Equiv.swap a b
  have hτa : τ a = b := by simp [τ, hb]
  have hτb : τ b = a := by simp [τ, ha]
  have hτo : ∀ x, x ≠ a → x ≠ b → τ x = D.val x := fun x h1 h2 ↦ by
    simp [τ, Equiv.swap_apply_of_ne_of_ne h1 h2]
  obtain ⟨hinv, hnc, hdef⟩ := Equiv.Perm.isHalfDiagram_iff.mp D.2.1
  rw [Equiv.Perm.isNoncrossingMatching_iff] at hnc
  refine ⟨τ, Equiv.Perm.isHalfDiagram_iff.mpr ⟨?_,
    Equiv.Perm.isNoncrossingMatching_iff.mpr ?_, ?_⟩, ?_⟩
  · intro x
    by_cases hxa : x = a; · rw [hxa, hτa, hτb]
    by_cases hxb : x = b; · rw [hxb, hτb, hτa]
    rw [hτo x hxa hxb, hτo (D.val x) (fun h ↦ hxa (D.val.injective (h.trans ha.symm)))
      (fun h ↦ hxb (D.val.injective (h.trans hb.symm))), hinv x]
  · intro u v huv hvτ hlt
    by_cases hua : u = a
    · subst hua; rw [hτa] at hvτ hlt; rw [hτo v huv.ne' hvτ.ne] at hlt; exact hdef hvτ hlt hb
    by_cases hub : u = b; · subst hub; rw [hτb] at hvτ; exact lt_asymm hab (huv.trans hvτ)
    rw [hτo u hua hub] at hvτ hlt
    by_cases hva : v = a; · subst hva; exact hdef huv hvτ ha
    by_cases hvb : v = b; · subst hvb; rw [hτb] at hlt; exact lt_asymm hab (hvτ.trans hlt)
    rw [hτo v hva hvb] at hlt; exact hnc huv hvτ hlt
  · intro u x hux hxu hx
    have hxa : x ≠ a := fun h ↦ hab.ne (by rw [← h, ← hx, h, hτa])
    have hxb : x ≠ b := fun h ↦ hab.ne' (by rw [← h, ← hx, h, hτb])
    rw [hτo x hxa hxb] at hx
    by_cases hua : u = a
    · subst hua; rw [hτa] at hxu; exact no_defect_between_defectEmb D j hux hxu hx
    by_cases hub : u = b; · subst hub; rw [hτb] at hxu; exact lt_asymm hab (hux.trans hxu)
    rw [hτo u hua hub] at hxu; exact hdef hux hxu hx
  · have hfilt : (Finset.univ.filter fun x : Fin L ↦ τ x = x) =
        ((Finset.univ.filter fun x : Fin L ↦ D.val x = x).erase a).erase b := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hxa : x = a; · subst hxa; simp [hτa, hab.ne']
      by_cases hxb : x = b; · subst hxb; simp [hτb, hab.ne]
      simp [hτo x hxa hxb, hxa, hxb]
    have ha_mem : a ∈ Finset.univ.filter fun x : Fin L ↦ D.val x = x :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
    have hb_mem : b ∈ (Finset.univ.filter fun x : Fin L ↦ D.val x = x).erase a :=
      Finset.mem_erase.mpr ⟨hab.ne', Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩
    rw [hfilt, Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem ha_mem, D.2.2]; omega

private lemma singletOp_pairAdjDefects {L k : ℕ} (D : TauCeti.HalfDiagram L (k + 2))
    (j : Fin (k + 1)) :
    singletOp (defectEmb D ⟨j.1, by omega⟩) (defectEmb D ⟨j.1 + 1, by omega⟩)
        (hulthenHalfVec D) =
      hulthenHalfVec (pairAdjDefects D j) := by
  classical
  set a : Fin L := defectEmb D ⟨j.1, by omega⟩
  set b : Fin L := defectEmb D ⟨j.1 + 1, by omega⟩
  have hab : a < b := (defectEmb D).strictMono (Fin.mk_lt_mk.mpr (by omega))
  have ha : D.val a = a := defectEmb_isDefect D ⟨j.1, by omega⟩
  have hb : D.val b = b := defectEmb_isDefect D ⟨j.1 + 1, by omega⟩
  have hval_a : (pairAdjDefects D j).val a = b := by simp [pairAdjDefects, a, b, hb]
  have hval_b : (pairAdjDefects D j).val b = a := by simp [pairAdjDefects, a, b, ha]
  have hval_o : ∀ x, x ≠ a → x ≠ b → (pairAdjDefects D j).val x = D.val x := fun x h1 h2 ↦ by
    simp [pairAdjDefects, a, b, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hleft : leftEndpoints (pairAdjDefects D j) = insert a (leftEndpoints D) := by
    ext x; simp only [mem_leftEndpoints, Finset.mem_insert]
    by_cases hxa : x = a; · subst hxa; simp [hval_a, hab]
    by_cases hxb : x = b; · subst hxb; simp [hval_b, hb, not_lt.mpr hab.le, hab.ne']
    simp [hval_o x hxa hxb, hxa]
  have hprod : ∀ s : Finset (Fin L), (∀ x ∈ s, (pairAdjDefects D j).val x = D.val x) →
      singletProdOp s (pairAdjDefects D j).val = singletProdOp s D.val := fun s hs ↦ by
    induction s using Finset.induction_on with
    | empty => rw [singletProdOp_empty, singletProdOp_empty]
    | insert u s hu ih =>
      rw [singletProdOp_insert hu, singletProdOp_insert hu, hs u (Finset.mem_insert_self u s),
        ih fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)]
  have hcongr : ∀ x ∈ leftEndpoints D, (pairAdjDefects D j).val x = D.val x := fun x hx ↦
    hval_o x (fun h ↦ lt_irrefl _ (ha ▸ h ▸ (mem_leftEndpoints D x).mp hx))
      (fun h ↦ lt_irrefl _ (hb ▸ h ▸ (mem_leftEndpoints D x).mp hx))
  rw [hulthenHalfVec_def, hulthenHalfVec_def, hleft, singletProdOp_insert (by simp [ha]),
    LinearMap.comp_apply, hval_a, hprod (leftEndpoints D) hcongr]

private lemma totalSpinMinus_hulthenHalfVec {L k : ℕ} (D : TauCeti.HalfDiagram L k) :
    totalSpinMinus L (hulthenHalfVec D) =
      ∑ α ∈ Finset.univ.filter (fun α : Fin L ↦ D.val α = α),
        spinMinus α (hulthenHalfVec D) := by
  classical
  have hinv := (Equiv.Perm.isHalfDiagram_iff.mp D.2.1).1
  let R : Finset (Fin L) := Finset.univ.filter fun α ↦ D.val α < α
  let F : Finset (Fin L) := Finset.univ.filter fun α ↦ D.val α = α
  have hdisjLR : Disjoint (leftEndpoints D) R := Finset.disjoint_left.mpr fun α h1 h2 ↦
    lt_asymm ((mem_leftEndpoints D α).mp h1) (Finset.mem_filter.mp h2).2
  have hdisjF : Disjoint (leftEndpoints D ∪ R) F := Finset.disjoint_left.mpr fun α h1 h2 ↦ by
    have hEq := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with hL | hR
    · exact lt_irrefl _ (hEq ▸ (mem_leftEndpoints D α).mp hL)
    · exact lt_irrefl _ (hEq ▸ (Finset.mem_filter.mp hR).2)
  have hunion : (leftEndpoints D ∪ R) ∪ F = Finset.univ := by
    ext α; simp only [Finset.mem_union, mem_leftEndpoints, R, F, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    rcases lt_trichotomy α (D.val α) with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h.symm
    · exact Or.inl (Or.inr h)
  have hRsum : ∑ β ∈ R, spinMinus β (hulthenHalfVec D) =
      ∑ α ∈ leftEndpoints D, spinMinus (D.val α) (hulthenHalfVec D) :=
    (Finset.sum_bij (fun α _ ↦ D.val α)
      (fun α hα ↦ by simpa [R, hinv α] using (mem_leftEndpoints D α).mp hα)
      (fun _ _ _ _ h ↦ D.val.injective h)
      (fun β hβ ↦ ⟨D.val β, (mem_leftEndpoints D _).mpr
        (by simpa [hinv β] using (Finset.mem_filter.mp hβ).2), hinv β⟩)
      fun _ _ ↦ rfl).symm
  have hpair : ∀ α ∈ leftEndpoints D,
      spinMinus α (hulthenHalfVec D) + spinMinus (D.val α) (hulthenHalfVec D) = 0 := fun α hα ↦ by
    have hkill : (spinMinus α + spinMinus (D.val α)) ∘ₗ singletOp α (D.val α) = 0 := by
      rw [singletOp_def, LinearMap.comp_smul, LinearMap.add_comp, LinearMap.comp_sub,
        LinearMap.comp_sub, spinMinus_comp_spinMinus_same, spinMinus_comp_spinMinus_same,
        spinMinus_comm (D.val α) α]
      ext ψ x; simp
    have hvec : hulthenHalfVec D =
        singletOp α (D.val α) (singletProdOp ((leftEndpoints D).erase α) D.val (allUpKet L)) := by
      rw [hulthenHalfVec_def]; conv_lhs => rw [← Finset.insert_erase hα]
      rw [singletProdOp_insert (Finset.notMem_erase α _), LinearMap.comp_apply]
    rw [hvec]; simpa using LinearMap.congr_fun hkill _
  rw [totalSpinMinus_def, LinearMap.sum_apply]; conv_lhs => rw [← hunion]
  rw [Finset.sum_union hdisjF, Finset.sum_union hdisjLR, hRsum, ← Finset.sum_add_distrib,
    Finset.sum_eq_zero hpair, zero_add]

private lemma sum_sub_eq_telescoping {M : Type*} [AddCommGroup M] :
    ∀ {k : ℕ} (f : Fin (k + 2) → M) (g : M),
      ∑ m : Fin (k + 2), (f m - g) =
        (∑ j : Fin (k + 1), (j.1 + 1) • (f ⟨j.1, by omega⟩ - f ⟨j.1 + 1, by omega⟩)) +
          (k + 2) • (f ⟨k + 1, by omega⟩ - g)
  | 0, f, g => by
    change ∑ m : Fin 2, (f m - g) =
      (∑ j : Fin 1, (j.1 + 1) • (f ⟨j.1, by omega⟩ - f ⟨j.1 + 1, by omega⟩)) +
        2 • (f ⟨1, by omega⟩ - g)
    rw [Fin.sum_univ_two, Fin.sum_univ_one]
    simp only [Fin.val_zero, zero_add, one_smul, two_smul]
    change (f 0 - g) + (f 1 - g) = (f 0 - f 1) + ((f 1 - g) + (f 1 - g)); abel
  | k + 1, f, g => by
    rw [Fin.sum_univ_castSucc, sum_sub_eq_telescoping (fun m : Fin (k + 2) ↦ f m.castSucc) g]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    have hstep : (k + 2) • (f ⟨k + 1, by omega⟩ - g) + (f (Fin.last (k + 2)) - g) =
        (k + 2) • (f ⟨k + 1, by omega⟩ - f (Fin.last (k + 2))) +
          (k + 3) • (f (Fin.last (k + 2)) - g) := by
      rw [succ_nsmul _ (k + 2), ← add_assoc, ← smul_add]; congr 2; abel
    simp only [Fin.val_castSucc, Fin.val_last]
    calc
      (∑ j : Fin (k + 1), (j.1 + 1) • (f ⟨j.1, by omega⟩ - f ⟨j.1 + 1, by omega⟩)) +
        (k + 2) • (f ⟨k + 1, by omega⟩ - g) + (f (Fin.last (k + 2)) - g)
          = (∑ j : Fin (k + 1), (j.1 + 1) • (f ⟨j.1, by omega⟩ - f ⟨j.1 + 1, by omega⟩)) +
              ((k + 2) • (f ⟨k + 1, by omega⟩ - g) + (f (Fin.last (k + 2)) - g)) := by abel
      _ = (∑ j : Fin (k + 1), (j.1 + 1) • (f ⟨j.1, by omega⟩ - f ⟨j.1 + 1, by omega⟩)) +
            (k + 2) • (f ⟨k + 1, by omega⟩ - f (Fin.last (k + 2))) +
              (k + 3) • (f (Fin.last (k + 2)) - g) := by rw [hstep]; abel
      _ = _ := rfl

private lemma spinMinus_sub_eq_sqrt_singletOp {L : ℕ} (α β : Fin L) (ψ : QubitSpace L) :
    spinMinus α ψ - spinMinus β ψ = ((Real.sqrt 2 : ℝ) : ℂ) • singletOp α β ψ := by
  have hsqrt : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  rw [singletOp_def, LinearMap.smul_apply, LinearMap.sub_apply, smul_smul,
    mul_inv_cancel₀ hsqrt, one_smul]

private lemma couple_hulthenHalfVec {L k : ℕ} (D : TauCeti.HalfDiagram L (k + 2)) :
    embedLast L false (totalSpinMinus L (hulthenHalfVec D)) -
        ((k + 2 : ℕ) : ℂ) • embedLast L true (hulthenHalfVec D) =
      (∑ j : Fin (k + 1),
          (((j.1 + 1 : ℝ) * Real.sqrt 2 : ℝ) : ℂ) •
            hulthenHalfVec (extDefect L k (pairAdjDefects D j))) +
        (((k + 2 : ℝ) * Real.sqrt 2 : ℝ) : ℂ) • hulthenHalfVec (extArc L k D) := by
  rw [totalSpinMinus_hulthenHalfVec D, map_sum]
  have hsum_emb :
      ∑ α ∈ Finset.univ.filter (fun α : Fin L ↦ D.val α = α),
          embedLast L false (spinMinus α (hulthenHalfVec D)) =
        ∑ m : Fin (k + 2),
          spinMinus (defectEmb D m).castSucc (embedLast L false (hulthenHalfVec D)) := by
    conv_lhs => rw [← Finset.map_orderEmbOfFin_univ _ D.2.2, Finset.sum_map]
    exact Finset.sum_congr rfl fun m _ ↦
      (spinMinus_castSucc_embedLast false (defectEmb D m) (hulthenHalfVec D)).symm
  rw [hsum_emb, ← spinMinus_last_embedLast_false]
  have hconst : ((k + 2 : ℕ) : ℂ) •
        spinMinus (Fin.last L) (embedLast L false (hulthenHalfVec D)) =
      ∑ _m : Fin (k + 2), spinMinus (Fin.last L) (embedLast L false (hulthenHalfVec D)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  rw [hconst, ← Finset.sum_sub_distrib,
    sum_sub_eq_telescoping
      (fun m ↦ spinMinus (defectEmb D m).castSucc (embedLast L false (hulthenHalfVec D)))
      (spinMinus (Fin.last L) (embedLast L false (hulthenHalfVec D)))]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [spinMinus_sub_eq_sqrt_singletOp, singletOp_castSucc_embedLast, singletOp_pairAdjDefects,
      ← hulthenHalfVec_extDefect, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 1; push_cast; ring
  · rw [defectEmb_last D, spinMinus_sub_eq_sqrt_singletOp, ← hulthenHalfVec_extArc,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 1; push_cast; ring

end DefectPairing

/-! ### Block structure and positivity of the shifted truncated Hulthén matrix -/

section BlockStructure

private lemma openChainBondMatrix_offDiag_le_zero {L k : ℕ} (i : Fin (L - 1))
    {D' D : TauCeti.HalfDiagram L k} (_hne : D' ≠ D) : openChainBondMatrix i D' D ≤ 0 := by
  rw [openChainBondMatrix_def]; split_ifs <;> norm_num

private lemma truncShiftMatrix_topLeft {L k : ℕ} (D₁' D₁ : TauCeti.HalfDiagram L k) :
    truncShiftMatrix L k (extDefect L k D₁') (extDefect L k D₁) =
      openChainShiftMatrix L k D₁' D₁ := by
  have h1 := truncHamiltonian_hulthenHalfVec (extDefect L k D₁)
  have h2 : truncHamiltonian L (hulthenHalfVec (extDefect L k D₁)) =
      ∑ D : TauCeti.HalfDiagram (L + 1) (k + 1),
        (Sum.elim (fun E ↦ (openChainHulthenMatrix L k E D₁ : ℂ)) (fun _ ↦ (0 : ℂ))
          ((halfDiagramBranchEquiv L k).symm D)) • hulthenHalfVec D := by
    rw [hulthenHalfVec_extDefect, truncHamiltonian_embedLast, openChainHamiltonian_hulthenHalfVec,
      map_sum, ← Equiv.sum_comp (halfDiagramBranchEquiv L k), Fintype.sum_sum_type]
    simp only [halfDiagramBranchEquiv_inl, halfDiagramBranchEquiv_inr, branchSymm_extDefect,
      branchSymm_extArc, Sum.elim_inl, Sum.elim_inr, zero_smul, Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr rfl fun E _ ↦ by rw [map_smul, hulthenHalfVec_extDefect]
  have hdiff : ∑ D : TauCeti.HalfDiagram (L + 1) (k + 1),
      ((truncHulthenMatrix L k D (extDefect L k D₁) : ℂ) -
        Sum.elim (fun E ↦ (openChainHulthenMatrix L k E D₁ : ℂ)) (fun _ ↦ (0 : ℂ))
          ((halfDiagramBranchEquiv L k).symm D)) • hulthenHalfVec D = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib]; rw [← h1, ← h2, sub_self]
  have hcoeff := Fintype.linearIndependent_iff.mp (linearIndependent_hulthenHalfVec (L + 1) (k + 1))
    _ hdiff (extDefect L k D₁')
  rw [branchSymm_extDefect, Sum.elim_inl, sub_eq_zero] at hcoeff
  have hmat := Complex.ofReal_inj.mp hcoeff
  rw [truncShiftMatrix, openChainShiftMatrix_def, Matrix.sub_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.smul_apply, hmat]
  by_cases hEq : D₁' = D₁
  · subst hEq; simp
  · simp [hEq, (extDefect_injective L k).ne hEq]

private lemma truncShiftMatrix_topRight_nonneg {L k : ℕ} (D₁' : TauCeti.HalfDiagram L k)
    (D₂ : TauCeti.HalfDiagram L (k + 2)) :
    0 ≤ truncShiftMatrix L k (extDefect L k D₁') (extArc L k D₂) := by
  have hne := extDefect_ne_extArc D₁' D₂
  rw [truncShiftMatrix, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hne,
    smul_zero, zero_sub, truncHulthenMatrix, Matrix.sum_apply, neg_nonneg]
  exact Finset.sum_nonpos fun i _ ↦ openChainBondMatrix_offDiag_le_zero (castBond i) hne

private lemma exists_halfDiagram_last_two_defects {L k : ℕ} (hk : k + 2 ≤ L) (he : Even (L + k)) :
    ∃ D : TauCeti.HalfDiagram L (k + 2),
      D.val ⟨L - 2, by omega⟩ = ⟨L - 2, by omega⟩ ∧
      D.val ⟨L - 1, by omega⟩ = ⟨L - 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 2 := ⟨L - 2, by omega⟩
  have hme : Even (m + k) := by rcases he with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
  let D₀ : TauCeti.HalfDiagram m k := canonicalHalfDiagram (by omega) hme
  let D₁ : TauCeti.HalfDiagram (m + 1) (k + 1) :=
    ((TauCeti.HalfDiagram.lastDefectEquiv m k).symm D₀).1
  let D₂ : TauCeti.HalfDiagram (m + 2) (k + 2) :=
    ((TauCeti.HalfDiagram.lastDefectEquiv (m + 1) (k + 1)).symm D₁).1
  refine ⟨D₂, ?_, ?_⟩
  · rw [show (⟨m + 2 - 2, by omega⟩ : Fin (m + 2)) = (Fin.last m).castSucc from Fin.ext (by simp)]
    exact (TauCeti.HalfDiagram.lastDefectEquiv_symm_apply_castSucc D₁ (Fin.last m)).trans
      (congrArg Fin.castSucc (TauCeti.HalfDiagram.lastDefectEquiv_symm_apply_last D₀))
  · rw [show (⟨m + 2 - 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) from Fin.ext (by simp)]
    exact TauCeti.HalfDiagram.lastDefectEquiv_symm_apply_last D₁

private lemma exists_truncShiftMatrix_topRight_pos {L k : ℕ} (hk : k + 2 ≤ L) (he : Even (L + k)) :
    ∃ (D₁' : TauCeti.HalfDiagram L k) (D₂ : TauCeti.HalfDiagram L (k + 2)),
      0 < truncShiftMatrix L k (extDefect L k D₁') (extArc L k D₂) := by
  obtain ⟨D₂, hdef1, hdef2⟩ := exists_halfDiagram_last_two_defects hk he
  set a : Fin L := ⟨L - 2, by omega⟩
  set b : Fin L := ⟨L - 1, by omega⟩
  set i₀ : Fin (L - 1) := ⟨L - 2, by omega⟩
  have hr : TauCeti.HalfDiagram.rightmostDefect D₂ = b :=
    (TauCeti.HalfDiagram.eq_rightmostDefect D₂ hdef2
      fun i _ ↦ Fin.le_def.mpr (by have := i.2; dsimp [b]; omega)).symm
  have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [a, b] at this; omega
  have hαβ : a.castSucc ≠ b.castSucc := (Fin.castSucc_injective L).ne hab
  have ha_fix : (extArc L k D₂).val a.castSucc = a.castSucc := by simp [extArc, hr, hab, hdef1]
  have hb_arc : (extArc L k D₂).val b.castSucc = Fin.last L := by simp [extArc, hr]
  have hfin_a : (⟨(castBond i₀).1, by omega⟩ : Fin (L + 1)) = a.castSucc := rfl
  have hfin_b : (⟨(castBond i₀).1 + 1, by omega⟩ : Fin (L + 1)) = b.castSucc :=
    Fin.ext (by simp [castBond, i₀, b]; omega)
  have hnot_arc : (extArc L k D₂).val a.castSucc ≠ b.castSucc := by rw [ha_fix]; exact hαβ
  have hnot_dd : ¬ ((extArc L k D₂).val a.castSucc = a.castSucc ∧
      (extArc L k D₂).val b.castSucc = b.castSucc) := fun h ↦
    (Fin.castSucc_ne_last b) (hb_arc.symm.trans h.2).symm
  set E : TauCeti.HalfDiagram (L + 1) (k + 1) := tlAdjStep (castBond i₀) (extArc L k D₂)
  have hbond : heisenbergBond a.castSucc b.castSucc (hulthenHalfVec (extArc L k D₂)) =
      (-(1 / 2 : ℂ)) • hulthenHalfVec E := by
    have h := heisenbergBond_hulthenHalfVec (castBond i₀) (extArc L k D₂)
    rwa [hfin_a, hfin_b, ite_eq_right hnot_arc, ite_eq_right hnot_dd] at h
  have hvanish : ∀ y : Fin (L + 1) → Bool, y (Fin.last L) = true →
      y a.castSucc ≠ y b.castSucc → (hulthenHalfVec (extArc L k D₂)).ofLp y = 0 := by
    intro y hyl hyne
    rw [hulthenHalfVec_apply]
    refine ite_eq_right fun ⟨h1, h2⟩ ↦ hyne ?_
    have hya : y a.castSucc = false := h1 a.castSucc ha_fix
    have hyb : y b.castSucc ≠ true := by
      have := h2 b.castSucc (by rw [hb_arc]; exact Fin.castSucc_lt_last b)
      rwa [hb_arc, hyl] at this
    cases h : y b.castSucc <;> simp_all
  have hE_last : E.val (Fin.last L) = Fin.last L := by
    have hlead_ne : leadingBit E (Fin.last L) ≠ true := fun htrue ↦ by
      have hEval : (heisenbergBond a.castSucc b.castSucc
          (hulthenHalfVec (extArc L k D₂))).ofLp (leadingBit E) = 0 := by
        rw [heisenbergBond_apply hαβ]
        by_cases heq : leadingBit E a.castSucc = leadingBit E b.castSucc
        · have hswap : leadingBit E ∘ Equiv.swap a.castSucc b.castSucc = leadingBit E := by
            funext γ; by_cases h1 : γ = a.castSucc; · subst h1; simp [heq]
            by_cases h2 : γ = b.castSucc; · subst h2; simp [heq]
            simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
          rw [hswap, sub_self, mul_zero]
        · have hswap_last :
              (leadingBit E ∘ Equiv.swap a.castSucc b.castSucc) (Fin.last L) = true := by
            simpa [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last a).symm
              (Fin.castSucc_ne_last b).symm] using htrue
          have hswap_ne : (leadingBit E ∘ Equiv.swap a.castSucc b.castSucc) a.castSucc ≠
              (leadingBit E ∘ Equiv.swap a.castSucc b.castSucc) b.castSucc := by
            simpa using Ne.symm heq
          rw [hvanish _ htrue heq, hvanish _ hswap_last hswap_ne, sub_self, mul_zero]
      rw [hbond, PiLp.smul_apply, smul_eq_mul] at hEval
      exact hulthenHalfVec_leadingBit_ne_zero E
        ((mul_eq_zero.mp hEval).resolve_left (by norm_num))
    have hnotlt : ¬ E.val (Fin.last L) < Fin.last L := by
      simpa [leadingBit_def] using hlead_ne
    exact le_antisymm (Fin.le_last _) (not_lt.mp hnotlt)
  set D₁' : TauCeti.HalfDiagram L k := TauCeti.HalfDiagram.lastDefectEquiv L k ⟨E, hE_last⟩
  have hD₁'_eq : extDefect L k D₁' = E :=
    congrArg Subtype.val ((TauCeti.HalfDiagram.lastDefectEquiv L k).symm_apply_apply ⟨E, hE_last⟩)
  refine ⟨D₁', D₂, ?_⟩
  have hne := extDefect_ne_extArc D₁' D₂
  rw [truncShiftMatrix, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hne,
    smul_zero, zero_sub, truncHulthenMatrix, Matrix.sum_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_pos'
    (fun i _ ↦ neg_nonneg.mpr (openChainBondMatrix_offDiag_le_zero (castBond i) hne))
    ⟨i₀, Finset.mem_univ i₀, ?_⟩
  rw [openChainBondMatrix_def, hfin_a, hfin_b, ite_eq_right hnot_arc, ite_eq_right hnot_dd,
    ite_eq_left hD₁'_eq]
  norm_num

end BlockStructure

/-! ### Main FOEL theorems for the open spin chain $C_L$ -/

section MainTheorems

/-- **Ferromagnetic ordering of energy levels (half-integer spin form)** for the open-chain
ferromagnetic Heisenberg Hamiltonian $H^{\mathrm{FM}}(C_L)$ (Section 2, Proposition [NSSfoel],
lines 361–369; Nachtergaele–Spitzer–Starr 2004): for all $k + 2 \le L$ with $L + k$ even,
$E_{\min}^{\mathrm{FM}}((k + 2)/2; C_L) < E_{\min}^{\mathrm{FM}}(k/2; C_L)$. -/
theorem openChain_ferromagnetic_ordering_half {L k : ℕ} (hk : k + 2 ≤ L) (he : Even (L + k)) :
    minEnergy (openChainHamiltonian L) (spinSectorHalf L (k + 2)) <
      minEnergy (openChainHamiltonian L) (spinSectorHalf L k) := by
  classical
  have hk0 : k ≤ L := by omega
  have he2 : Even (L + (k + 2)) := by rcases he with ⟨r, hr⟩; exact ⟨r + 1, by omega⟩
  obtain ⟨r₁, _, ⟨v₁, hv₁, hA₁v₁⟩, ⟨u₁, hu₁, hu₁A₁⟩⟩ := exists_perron_right_and_left hk0 he
  obtain ⟨r₂, _, ⟨v₂, hv₂, hA₂v₂⟩, _⟩ := exists_perron_right_and_left hk he2
  rw [minEnergy_openChain_eq_sub_perron hk he2 hv₂ hA₂v₂,
    minEnergy_openChain_eq_sub_perron hk0 he hv₁ hA₁v₁]
  suffices hlt : r₁ < r₂ by linarith
  set φ₂ : QubitSpace L := ∑ D₂ : TauCeti.HalfDiagram L (k + 2), (v₂ D₂ : ℂ) • hulthenHalfVec D₂
  set Ω : QubitSpace (L + 1) :=
    embedLast L false (totalSpinMinus L φ₂) - ((k + 2 : ℕ) : ℂ) • embedLast L true φ₂
  have hΩ_eig : truncHamiltonian L Ω = (((L + 1 : ℝ) - r₂ : ℝ) : ℂ) • Ω := by
    have hcomm := LinearMap.congr_fun (commutatorOp_totalSpinMinus_openChainHamiltonian L) φ₂
    rw [commutatorOp_apply, LinearMap.zero_apply, sub_eq_zero] at hcomm
    rw [map_sub, map_smul, truncHamiltonian_embedLast, truncHamiltonian_embedLast, ← hcomm,
      openChainHamiltonian_perron_eig hA₂v₂, map_smul, map_smul, map_smul,
      smul_comm ((k + 2 : ℕ) : ℂ), ← smul_sub]
  let w₁ : TauCeti.HalfDiagram L k → ℝ := fun D₁ ↦
    ∑ D₂ : TauCeti.HalfDiagram L (k + 2), ∑ j : Fin (k + 1),
      if pairAdjDefects D₂ j = D₁ then v₂ D₂ * ((j.1 + 1 : ℝ) * Real.sqrt 2) else 0
  let w₂ : TauCeti.HalfDiagram L (k + 2) → ℝ := fun D₂ ↦ v₂ D₂ * ((k + 2 : ℝ) * Real.sqrt 2)
  let w : TauCeti.HalfDiagram (L + 1) (k + 1) → ℝ := fun D ↦
    Sum.elim w₁ w₂ ((halfDiagramBranchEquiv L k).symm D)
  have hw₁_nonneg : ∀ D₁, 0 ≤ w₁ D₁ := fun D₁ ↦
    Finset.sum_nonneg fun D₂ _ ↦ Finset.sum_nonneg fun j _ ↦ by
      split_ifs
      · have := hv₂ D₂; positivity
      · exact le_rfl
  have hw₂_pos : ∀ D₂, 0 < w₂ D₂ := fun D₂ ↦ by have := hv₂ D₂; positivity
  have hΩ_expand : Ω = ∑ D : TauCeti.HalfDiagram (L + 1) (k + 1), (w D : ℂ) • hulthenHalfVec D := by
    have h1 : Ω = ∑ D₂ : TauCeti.HalfDiagram L (k + 2),
        (v₂ D₂ : ℂ) • (embedLast L false (totalSpinMinus L (hulthenHalfVec D₂)) -
          ((k + 2 : ℕ) : ℂ) • embedLast L true (hulthenHalfVec D₂)) := by
      simp only [Ω, φ₂, map_sum, map_smul, Finset.smul_sum, ← Finset.sum_sub_distrib, smul_sub,
        smul_comm ((k + 2 : ℕ) : ℂ)]
    rw [h1]
    simp_rw [couple_hulthenHalfVec, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
    rw [← Equiv.sum_comp (halfDiagramBranchEquiv L k), Fintype.sum_sum_type]
    simp only [w, halfDiagramBranchEquiv_inl, halfDiagramBranchEquiv_inr, branchSymm_extDefect,
      branchSymm_extArc, Sum.elim_inl, Sum.elim_inr]
    congr 1
    · have hswap :
          ∑ D₁ : TauCeti.HalfDiagram L k, (w₁ D₁ : ℂ) • hulthenHalfVec (extDefect L k D₁) =
            ∑ D₂ : TauCeti.HalfDiagram L (k + 2), ∑ j : Fin (k + 1),
              ∑ D₁ : TauCeti.HalfDiagram L k,
                (if pairAdjDefects D₂ j = D₁ then
                  ((v₂ D₂ * ((j.1 + 1 : ℝ) * Real.sqrt 2) : ℝ) : ℂ) else 0) •
                  hulthenHalfVec (extDefect L k D₁) := by
        simp_rw [w₁, Complex.ofReal_sum, Finset.sum_smul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun D₂ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun D₁ _ ↦ ?_
        split_ifs <;> simp
      rw [hswap]
      refine Finset.sum_congr rfl fun D₂ _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [ite_smul, Complex.ofReal_mul]
    · refine Finset.sum_congr rfl fun D₂ _ ↦ ?_; simp [w₂, Complex.ofReal_mul]
  have hBw : truncShiftMatrix L k *ᵥ w = r₂ • w := by
    have hHw_c : ∑ D' : TauCeti.HalfDiagram (L + 1) (k + 1),
        (((truncHulthenMatrix L k *ᵥ w) D' - ((L + 1 : ℝ) - r₂) * w D' : ℝ) : ℂ) •
          hulthenHalfVec D' = 0 := by
      simp_rw [Complex.ofReal_sub, Complex.ofReal_mul, sub_smul, Finset.sum_sub_distrib,
        ← mulVec_map_ofReal_apply, ← truncHamiltonian_sum_hulthenHalfVec, ← hΩ_expand, hΩ_eig,
        ← smul_smul, ← Finset.smul_sum, ← hΩ_expand, sub_self]
    ext D'
    have hr0 : (truncHulthenMatrix L k *ᵥ w) D' - ((L + 1 : ℝ) - r₂) * w D' = 0 :=
      Complex.ofReal_eq_zero.mp <| Fintype.linearIndependent_iff.mp
        (linearIndependent_hulthenHalfVec (L + 1) (k + 1)) _ hHw_c D'
    rw [truncShiftMatrix, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith
  let c : TauCeti.HalfDiagram L k → ℝ := fun D₁' ↦
    ∑ D₂ : TauCeti.HalfDiagram L (k + 2),
      truncShiftMatrix L k (extDefect L k D₁') (extArc L k D₂) * w₂ D₂
  have hblock : openChainShiftMatrix L k *ᵥ w₁ + c = r₂ • w₁ := by
    ext D₁'; have hrow := congrFun hBw (extDefect L k D₁')
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w, branchSymm_extDefect,
      Sum.elim_inl] at hrow ⊢
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (halfDiagramBranchEquiv L k),
      Fintype.sum_sum_type] at hrow
    simp only [halfDiagramBranchEquiv_inl, halfDiagramBranchEquiv_inr, branchSymm_extDefect,
      branchSymm_extArc, Sum.elim_inl, Sum.elim_inr, truncShiftMatrix_topLeft] at hrow
    simpa [Matrix.mulVec, dotProduct, c] using hrow
  have hc_nonneg : ∀ D₁', 0 ≤ c D₁' := fun D₁' ↦
    Finset.sum_nonneg fun D₂ _ ↦
      mul_nonneg (truncShiftMatrix_topRight_nonneg D₁' D₂) (hw₂_pos D₂).le
  obtain ⟨D₁₀, D₂₀, hpos⟩ := exists_truncShiftMatrix_topRight_pos hk he
  have hc_pos : 0 < c D₁₀ := Finset.sum_pos'
    (fun D₂ _ ↦ mul_nonneg (truncShiftMatrix_topRight_nonneg D₁₀ D₂) (hw₂_pos D₂).le)
    ⟨D₂₀, Finset.mem_univ D₂₀, mul_pos hpos (hw₂_pos D₂₀)⟩
  have huc_pos : 0 < u₁ ⬝ᵥ c := Finset.sum_pos'
    (fun D₁' _ ↦ mul_nonneg (hu₁ D₁').le (hc_nonneg D₁'))
    ⟨D₁₀, Finset.mem_univ D₁₀, mul_pos (hu₁ D₁₀) hc_pos⟩
  have huw_nonneg : 0 ≤ u₁ ⬝ᵥ w₁ :=
    Finset.sum_nonneg fun D₁ _ ↦ mul_nonneg (hu₁ D₁).le (hw₁_nonneg D₁)
  have hpair : r₁ * (u₁ ⬝ᵥ w₁) + u₁ ⬝ᵥ c = r₂ * (u₁ ⬝ᵥ w₁) := by
    have h1 := congrArg (dotProduct u₁) hblock
    rw [dotProduct_add, Matrix.dotProduct_mulVec, hu₁A₁, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul] at h1
    exact h1
  nlinarith

/-- **Proposition [NSSfoel]** (Section 2, lines 361–369; Nachtergaele–Spitzer–Starr 2004):
for every even chain length $L$ and integer spin $S < L / 2$, the open-chain ferromagnetic
Heisenberg Hamiltonian satisfies strict ferromagnetic ordering of energy levels
$E_{\min}^{\mathrm{FM}}(S + 1; C_L) < E_{\min}^{\mathrm{FM}}(S; C_L)$. -/
theorem openChain_ferromagnetic_ordering {L S : ℕ} (hL : Even L) (hS : S < L / 2) :
    openChainMinEnergy L (S + 1) < openChainMinEnergy L S := by
  have hk : 2 * S + 2 ≤ L := by rcases hL with ⟨m, rfl⟩; omega
  have he : Even (L + 2 * S) := hL.add (even_two_mul S)
  rw [openChainMinEnergy_def, openChainMinEnergy_def, spinSector_eq_spinSectorHalf,
    spinSector_eq_spinSectorHalf, show 2 * (S + 1) = 2 * S + 2 by ring]
  exact openChain_ferromagnetic_ordering_half hk he

/-- The open-chain path graph $C_L$ satisfies the FOEL-$n$ inequality for every even $L$ and
$1 \le n \le L / 2$ (Section 2, line 389). -/
theorem openChainGraph_satisfiesFOEL {L n : ℕ} (hL : Even L) (hn1 : 1 ≤ n) (hn2 : n ≤ L / 2) :
    SatisfiesFOEL (openChainGraph L) n := by
  rw [SatisfiesFOEL_def, graphMinEnergy_openChainGraph, graphMinEnergy_openChainGraph]
  exact openChain_ferromagnetic_ordering hL (by omega)

end MainTheorems

end Papers.arxiv_2307_12773
