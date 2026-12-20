import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Teorema975BloqueF108

/-!
# Teorema #975 de MILO (`f1_08`) — Verificación estructural y puente diofántico

Objetivo Lake autocontenido para el Teorema #975 (`f1_08`, Sección 8.55 de MILO):
- Reexporta el extracto puro `f1_08 : f1Libre 77 11 = true`.
- Certifica cuatro motores estructurales independientes:
  1. `identidad_pitagorica_y_paridad_f1_975`: identidad pitagórica universal de la Fórmula 1,
     congruencia `g_1(j) ≡ 1 (mod 4)` y cotas exactas `53773 ≤ g_1(j) ≤ 57073` con `17 ∤ g_1(j)`
     en todo el bloque `77 ≤ j ≤ 87`.
  2. `mod289_raices_K_de_g_975`: levantamiento de Hensel `mod 289` (`K ≡ 61g ∨ K ≡ 228g (mod 289)`).
  3. `exclusion_diofantica_bloque_f1_08_975`: puente diofántico completo que deduce `False` a partir
     de `f1_08` para toda cuádrupla `(N_*, g, K1, L1)` del bloque `77 ≤ j ≤ 87` en `1 ≤ N_* ≤ 6,034,536`.
  4. `testigo_unico_y_necesidad_bloque_f1_08_975`: realización entera exacta del único candidato del
     bloque que supera `pasaQR6M` (`j = 86, g = 56725, K1 = 12455, L1 = 42680, N_* = 6839825`),
     demostrando que satisface el sistema diofántico y `pasaFiltrosN854`, pero falla doblemente
     por `N_* > 6,034,536` y `gcd(g, N_*) = 25 ≠ 1`.
  5. `teorema_975_maestro`: conjunción certificada de `f1_08` y los motores estructurales.
-/

namespace CuadradosMagicos3x3.Nivel3.Seccion8_55.CierreAislado6M

private lemma sq_mod_sound_975 (m : Nat) (hm : 0 < m) (f : Nat → Bool)
    (hmod : ∀ x, f x = f (x % m))
    (hfin : ∀ r : Fin m, f (r.1 * r.1) = true) (L : Nat) :
    f (L * L) = true := by
  rw [hmod (L * L), Nat.mul_mod, ← hmod ((L % m) * (L % m))]
  exact hfin ⟨L % m, Nat.mod_lt L hm⟩

private lemma pasaQR6M_sq_975 (L : Nat) : pasaQR6M (L * L) = true := by
  have h16 : esSq16 (L * L) = true := sq_mod_sound_975 16 (by norm_num) esSq16 (fun _ => by simp [esSq16]) (by decide) L
  have h9  : esSq9  (L * L) = true := sq_mod_sound_975 9  (by norm_num) esSq9  (fun _ => by simp [esSq9])  (by decide) L
  have h5  : esSq5  (L * L) = true := sq_mod_sound_975 5  (by norm_num) esSq5  (fun _ => by simp [esSq5])  (by decide) L
  have h7  : esSq7  (L * L) = true := sq_mod_sound_975 7  (by norm_num) esSq7  (fun _ => by simp [esSq7])  (by decide) L
  have h11 : esSq11 (L * L) = true := sq_mod_sound_975 11 (by norm_num) esSq11 (fun _ => by simp [esSq11]) (by decide) L
  have h13 : esSq13 (L * L) = true := sq_mod_sound_975 13 (by norm_num) esSq13 (fun _ => by simp [esSq13]) (by decide) L
  have h19 : esSq19 (L * L) = true := sq_mod_sound_975 19 (by norm_num) esSq19 (fun _ => by simp [esSq19]) (by decide) L
  have h23 : esSq23 (L * L) = true := sq_mod_sound_975 23 (by norm_num) esSq23 (fun _ => by simp [esSq23]) (by decide) L
  have h29 : esSq29 (L * L) = true := sq_mod_sound_975 29 (by norm_num) esSq29 (fun _ => by simp [esSq29]) (by decide) L
  have h31 : esSq31 (L * L) = true := sq_mod_sound_975 31 (by norm_num) esSq31 (fun _ => by simp [esSq31]) (by decide) L
  have h37 : esSq37 (L * L) = true := sq_mod_sound_975 37 (by norm_num) esSq37 (fun _ => by simp [esSq37]) (by decide) L
  have h41 : esSq41 (L * L) = true := sq_mod_sound_975 41 (by norm_num) esSq41 (fun _ => by simp [esSq41]) (by decide) L
  have h43 : esSq43 (L * L) = true := sq_mod_sound_975 43 (by norm_num) esSq43 (fun _ => by simp [esSq43]) (by decide) L
  have h47 : esSq47 (L * L) = true := sq_mod_sound_975 47 (by norm_num) esSq47 (fun _ => by simp [esSq47]) (by decide) L
  have h53 : esSq53 (L * L) = true := sq_mod_sound_975 53 (by norm_num) esSq53 (fun _ => by simp [esSq53]) (by decide) L
  simp [pasaQR6M, h16, h9, h5, h7, h11, h13, h19, h23, h29, h31, h37, h41, h43, h47, h53]

private lemma allRange_sound_975 : ∀ n a (f : Nat → Bool),
    allRange a n f = true → ∀ x, a ≤ x → x < a + n → f x = true
  | 0, _, _, _, _, h1, h2 => by omega
  | n + 1, a, f, h, x, h1, h2 => by
    simp only [allRange, Bool.and_eq_true] at h
    by_cases hax : x = a
    · subst hax; exact h.1
    · exact allRange_sound_975 n (a + 1) f h.2 x (by omega) (by omega)

/-- **Motor 1:** Identidad pitagórica universal de la Fórmula 1, ley de paridad
`g_1(j) ≡ 1 (mod 4)` y caracterización completa del bloque `77 ≤ j ≤ 87`:
`53773 ≤ g_1(j) ≤ 57073` y `17 ∤ g_1(j)`. -/
theorem identidad_pitagorica_y_paridad_f1_975 (j : ℕ) :
    let z : ℤ := 2 * (j : ℤ) + 1
    let gNat : ℕ := (83521 + (2 * j + 1) * (2 * j + 1)) / 2
    let uInt : ℤ := (83521 - z ^ 2) / 2
    ((gNat : ℤ) ^ 2 = (289 : ℤ) ^ 2 * z ^ 2 + uInt ^ 2) ∧
    gNat % 4 = 1 ∧
    (77 ≤ j → j ≤ 87 → 53773 ≤ gNat ∧ gNat ≤ 57073 ∧ gNat % 17 ≠ 0) := by
  intro z gNat uInt
  have hg_closed : gNat = 41761 + 2 * (j * (j + 1)) := by
    have hexp : 83521 + (2 * j + 1) * (2 * j + 1) = 2 * (41761 + 2 * (j * (j + 1))) := by ring
    dsimp [gNat]
    rw [hexp, Nat.mul_div_right _ (by norm_num)]
  have h2gZ : (2 : ℤ) * (gNat : ℤ) = 83521 + z ^ 2 := by
    have hcast : (gNat : ℤ) = 41761 + 2 * ((j : ℤ) * ((j : ℤ) + 1)) := by
      rw [hg_closed]; push_cast; ring
    dsimp [z]
    linarith [hcast]
  have h2uZ : (2 : ℤ) * uInt = 83521 - z ^ 2 := by
    have hexp : 83521 - z ^ 2 = 2 * (41760 - 2 * (j : ℤ) * ((j : ℤ) + 1)) := by
      dsimp [z]; ring
    dsimp [uInt]
    rw [hexp, Int.mul_ediv_cancel_left _ (by norm_num)]
  refine ⟨?_, ?_, ?_⟩
  · have h4 : (4 : ℤ) * (gNat : ℤ) ^ 2 = (4 : ℤ) * ((289 : ℤ) ^ 2 * z ^ 2 + uInt ^ 2) := by
      calc (4 : ℤ) * (gNat : ℤ) ^ 2
          = ((2 : ℤ) * (gNat : ℤ)) ^ 2 := by ring
        _ = (83521 + z ^ 2) ^ 2 := by rw [h2gZ]
        _ = 4 * (289 : ℤ) ^ 2 * z ^ 2 + (83521 - z ^ 2) ^ 2 := by ring
        _ = 4 * (289 : ℤ) ^ 2 * z ^ 2 + ((2 : ℤ) * uInt) ^ 2 := by rw [← h2uZ]
        _ = 4 * ((289 : ℤ) ^ 2 * z ^ 2 + uInt ^ 2) := by ring
    linarith
  · rw [hg_closed]
    have hev : 2 ∣ j * (j + 1) := by
      rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k + 1), by ring⟩
      · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
    obtain ⟨t, ht⟩ := hev
    rw [ht]
    omega
  · intro hlo hhi
    have hcases : j = 77 ∨ j = 78 ∨ j = 79 ∨ j = 80 ∨ j = 81 ∨ j = 82 ∨
        j = 83 ∨ j = 84 ∨ j = 85 ∨ j = 86 ∨ j = 87 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, by decide, by decide⟩

/-- **Motor 2:** Levantamiento de Hensel `mod 289`: si `17 ∤ g` y `289 ∣ (g^2 - 8 K^2)`,
entonces necesariamente `K ≡ 61 g (mod 289)` o `K ≡ 228 g (mod 289)`. -/
theorem mod289_raices_K_de_g_975 (g K : ℕ)
    (hg17 : ¬ (17 ∣ g))
    (hdvd : (289 : ℤ) ∣ ((g : ℤ) ^ 2 - 8 * (K : ℤ) ^ 2)) :
    K % 289 = (61 * g) % 289 ∨ K % 289 = (228 * g) % 289 := by
  have hprod_dvd : (289 : ℤ) ∣ 8 * (((K : ℤ) - 61 * (g : ℤ)) * ((K : ℤ) + 61 * (g : ℤ))) := by
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨-(q + 103 * (g : ℤ) ^ 2), ?_⟩
    have h8_61 : (8 : ℤ) * 61 ^ 2 = 103 * 289 + 1 := by norm_num
    calc 8 * (((K : ℤ) - 61 * (g : ℤ)) * ((K : ℤ) + 61 * (g : ℤ)))
        = 8 * (K : ℤ) ^ 2 - (8 * 61 ^ 2) * (g : ℤ) ^ 2 := by ring
      _ = 8 * (K : ℤ) ^ 2 - (103 * 289 + 1) * (g : ℤ) ^ 2 := by rw [h8_61]
      _ = -((g : ℤ) ^ 2 - 8 * (K : ℤ) ^ 2) - 289 * (103 * (g : ℤ) ^ 2) := by ring
      _ = -(289 * q) - 289 * (103 * (g : ℤ) ^ 2) := by rw [hq]
      _ = 289 * -(q + 103 * (g : ℤ) ^ 2) := by ring
  have h289_prod : (289 : ℤ) ∣ ((K : ℤ) - 61 * (g : ℤ)) * ((K : ℤ) + 61 * (g : ℤ)) := by
    have hcop : IsCoprime (289 : ℤ) 8 := ⟨1, -36, by norm_num⟩
    exact hcop.dvd_of_dvd_mul_left hprod_dvd
  have h17_prime : Prime (17 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have h17_not_diff : ¬ ((17 : ℤ) ∣ ((K : ℤ) + 61 * (g : ℤ)) - ((K : ℤ) - 61 * (g : ℤ))) := by
    intro hd
    have h122 : (17 : ℤ) ∣ 122 * (g : ℤ) := by
      have : ((K : ℤ) + 61 * (g : ℤ)) - ((K : ℤ) - 61 * (g : ℤ)) = 122 * (g : ℤ) := by ring
      rwa [this] at hd
    have hcop122 : IsCoprime (17 : ℤ) 122 := ⟨-43, 6, by norm_num⟩
    have h17g : (17 : ℤ) ∣ (g : ℤ) := hcop122.dvd_of_dvd_mul_left h122
    exact hg17 (Int.natCast_dvd_natCast.mp h17g)
  have h17_prod : (17 : ℤ) ∣ ((K : ℤ) - 61 * (g : ℤ)) * ((K : ℤ) + 61 * (g : ℤ)) :=
    dvd_trans ⟨17, by norm_num⟩ h289_prod
  rcases h17_prime.dvd_or_dvd h17_prod with h17m | h17p
  · left
    have hnotp : ¬ ((17 : ℤ) ∣ (K : ℤ) + 61 * (g : ℤ)) := by
      intro hp; exact h17_not_diff (dvd_sub hp h17m)
    have hcop_p : IsCoprime (289 : ℤ) ((K : ℤ) + 61 * (g : ℤ)) := by
      have hcop17 : IsCoprime (17 : ℤ) ((K : ℤ) + 61 * (g : ℤ)) :=
        h17_prime.coprime_iff_not_dvd.mpr hnotp
      have hsq : (289 : ℤ) = 17 * 17 := by norm_num
      rw [hsq]
      exact hcop17.mul_left hcop17
    have h289m : (289 : ℤ) ∣ (K : ℤ) - 61 * (g : ℤ) := hcop_p.dvd_of_dvd_mul_right h289_prod
    omega
  · right
    have hnotm : ¬ ((17 : ℤ) ∣ (K : ℤ) - 61 * (g : ℤ)) := by
      intro hm; exact h17_not_diff (dvd_sub h17p hm)
    have hcop_m : IsCoprime (289 : ℤ) ((K : ℤ) - 61 * (g : ℤ)) := by
      have hcop17 : IsCoprime (17 : ℤ) ((K : ℤ) - 61 * (g : ℤ)) :=
        h17_prime.coprime_iff_not_dvd.mpr hnotm
      have hsq : (289 : ℤ) = 17 * 17 := by norm_num
      rw [hsq]
      exact hcop17.mul_left hcop17
    have h289p : (289 : ℤ) ∣ (K : ℤ) + 61 * (g : ℤ) := hcop_m.dvd_of_dvd_mul_left h289_prod
    have h289_228 : (289 : ℤ) ∣ (K : ℤ) - 228 * (g : ℤ) := by
      obtain ⟨t, ht⟩ := h289p
      refine ⟨t - (g : ℤ), ?_⟩
      linarith
    omega

/-- **Motor 3:** Puente diofántico completo desde el Teorema #975 (`f1_08`).
Ningún índice `j ∈ [77, 87]` de la Fórmula 1 admite solución coprima `(N_*, g, K1, L1)`
en la franja aislada `1 ≤ N_* ≤ 6,034,536` bajo `pasaFiltrosN854`. -/
theorem exclusion_diofantica_bloque_f1_08_975
    (j : ℕ) (hj_lo : 77 ≤ j) (hj_hi : j ≤ 87)
    (N_star g K1 L1 : ℤ)
    (hg_f1 : g.natAbs = (83521 + (2 * j + 1) * (2 * j + 1)) / 2)
    (hN_pos : 1 ≤ N_star)
    (hN_hi : N_star ≤ 6034536)
    (hfilt : pasaFiltrosN854 N_star.toNat = true)
    (hcop_gN : Nat.Coprime g.natAbs N_star.toNat)
    (h1 : K1 ^ 2 + L1 ^ 2 = 289 * N_star)
    (h2 : 9 * K1 ^ 2 + L1 ^ 2 = g ^ 2) :
    False := by
  have hN_nonneg : 0 ≤ N_star := by omega
  have hN_toNat : (N_star.toNat : ℤ) = N_star := Int.toNat_of_nonneg hN_nonneg
  have hprop := identidad_pitagorica_y_paridad_f1_975 j
  have hmod4 : g.natAbs % 4 = 1 := by rw [hg_f1]; exact hprop.2.1
  have hbounds := hprop.2.2 hj_lo hj_hi
  have hg_hi57 : g.natAbs ≤ 57073 := by rw [hg_f1]; exact hbounds.2.1
  have hg_mod17 : g.natAbs % 17 ≠ 0 := by rw [hg_f1]; exact hbounds.2.2
  have hg17_nat : ¬ (17 ∣ g.natAbs) := fun h => hg_mod17 (Nat.mod_eq_zero_of_dvd h)
  have hg_libre : gLibre6M g.natAbs = true := by
    rw [hg_f1]
    exact allRange_sound_975 11 77 _ f1_08 j hj_lo (by omega)
  have hcond_g : (g.natAbs % 17 == 0 || g.natAbs % 2 == 0 || 125282 < g.natAbs) = false := by
    have h17f : (g.natAbs % 17 == 0) = false := beq_false_of_ne hg_mod17
    have h2f : (g.natAbs % 2 == 0) = false := beq_false_of_ne (by omega)
    have hltf : decide (125282 < g.natAbs) = false := decide_eq_false (by omega)
    simp [h17f, h2f, hltf]
  dsimp [gLibre6M] at hg_libre
  rw [hcond_g] at hg_libre
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hg_libre
  have hg_sqZ : (g.natAbs : ℤ) ^ 2 = g ^ 2 := Int.natAbs_sq g
  have hK_sqZ : (K1.natAbs : ℤ) ^ 2 = K1 ^ 2 := Int.natAbs_sq K1
  have hL_sqZ : (L1.natAbs : ℤ) ^ 2 = L1 ^ 2 := Int.natAbs_sq L1
  have hdvd289 : (289 : ℤ) ∣ ((g.natAbs : ℤ) ^ 2 - 8 * (K1.natAbs : ℤ) ^ 2) := by
    refine ⟨N_star, ?_⟩; linarith [hg_sqZ, hK_sqZ, h1, h2]
  have hor := mod289_raices_K_de_g_975 g.natAbs K1.natAbs hg17_nat hdvd289
  have h9K_le : 9 * K1.natAbs * K1.natAbs ≤ g.natAbs * g.natAbs := by
    have hz : ((9 * K1.natAbs * K1.natAbs : ℕ) : ℤ) ≤ ((g.natAbs * g.natAbs : ℕ) : ℤ) := by
      have hg_m : (g.natAbs : ℤ) * (g.natAbs : ℤ) = g ^ 2 := by rw [← sq]; exact hg_sqZ
      have hK_m : (K1.natAbs : ℤ) * (K1.natAbs : ℤ) = K1 ^ 2 := by rw [← sq]; exact hK_sqZ
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      nlinarith [sq_nonneg L1, hg_m, hK_m, h2]
    exact_mod_cast hz
  have h8K_le : 8 * K1.natAbs * K1.natAbs ≤ g.natAbs * g.natAbs := by nlinarith
  have hL2_eq : g.natAbs * g.natAbs - 9 * K1.natAbs * K1.natAbs = L1.natAbs * L1.natAbs := by
    have hz : ((g.natAbs * g.natAbs - 9 * K1.natAbs * K1.natAbs : ℕ) : ℤ) =
        ((L1.natAbs * L1.natAbs : ℕ) : ℤ) := by
      rw [Nat.cast_sub h9K_le]
      have hg_m : (g.natAbs : ℤ) * (g.natAbs : ℤ) = g ^ 2 := by rw [← sq]; exact hg_sqZ
      have hK_m : (K1.natAbs : ℤ) * (K1.natAbs : ℤ) = K1 ^ 2 := by rw [← sq]; exact hK_sqZ
      have hL_m : (L1.natAbs : ℤ) * (L1.natAbs : ℤ) = L1 ^ 2 := by rw [← sq]; exact hL_sqZ
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      linarith [hg_m, hK_m, hL_m, h2]
    exact Int.ofNat.inj hz
  have hN_eq : (g.natAbs * g.natAbs - 8 * K1.natAbs * K1.natAbs) / 289 = N_star.toNat := by
    have hnum : g.natAbs * g.natAbs - 8 * K1.natAbs * K1.natAbs = 289 * N_star.toNat := by
      have hz : ((g.natAbs * g.natAbs - 8 * K1.natAbs * K1.natAbs : ℕ) : ℤ) =
          ((289 * N_star.toNat : ℕ) : ℤ) := by
        rw [Nat.cast_sub h8K_le]
        have hg_m : (g.natAbs : ℤ) * (g.natAbs : ℤ) = g ^ 2 := by rw [← sq]; exact hg_sqZ
        have hK_m : (K1.natAbs : ℤ) * (K1.natAbs : ℤ) = K1 ^ 2 := by rw [← sq]; exact hK_sqZ
        simp only [Nat.cast_mul, Nat.cast_ofNat]
        rw [hN_toNat]; linarith [hg_m, hK_m, h1, h2]
      exact Int.ofNat.inj hz
    rw [hnum, Nat.mul_div_right _ (by norm_num)]
  have hK_le : K1.natAbs ≤ 19024 := by
    by_contra hgt
    have hKge : 19025 ≤ K1.natAbs := by omega
    have hKsq : 19025 * 19025 ≤ K1.natAbs * K1.natAbs := Nat.mul_le_mul hKge hKge
    have hgsq : g.natAbs * g.natAbs ≤ 57073 * 57073 := Nat.mul_le_mul hg_hi57 hg_hi57
    have h9K : 9 * (K1.natAbs * K1.natAbs) = 9 * K1.natAbs * K1.natAbs := by ring
    omega
  have hq_lt : K1.natAbs / 289 < 150 := by omega
  have check_root : ∀ c : Nat, K1.natAbs % 289 = (c * g.natAbs) % 289 →
      raizLibre6M g.natAbs (g.natAbs * g.natAbs) c = true → False := by
    intro c hmod hrz
    dsimp [raizLibre6M] at hrz
    simp only [Bool.and_eq_true] at hrz
    set q := K1.natAbs / 289
    have hpar : parLibre6M g.natAbs (g.natAbs * g.natAbs) ((c * g.natAbs) % 289) q = true := by
      by_cases hq1 : q < 50
      · exact allRange_sound_975 50 0 _ hrz.1.1 q (by omega) hq1
      by_cases hq2 : q < 100
      · exact allRange_sound_975 50 50 _ hrz.1.2 q (by omega) hq2
      exact allRange_sound_975 50 100 _ hrz.2 q (by omega) (by omega)
    have hk_eq : (c * g.natAbs) % 289 + 289 * q = K1.natAbs := by omega
    dsimp [parLibre6M] at hpar
    rw [hk_eq] at hpar
    have hqr : pasaQR6M (g.natAbs * g.natAbs - 9 * K1.natAbs * K1.natAbs) = true := by
      rw [hL2_eq]; exact pasaQR6M_sq_975 L1.natAbs
    have hn_pos : N_star.toNat ≠ 0 := by omega
    have hn_le : ¬ (6034536 < N_star.toNat) := by omega
    have hgcd1 : Nat.gcd g.natAbs N_star.toNat = 1 := hcop_gN.gcd_eq_one
    have hnot_lt : ¬ (g.natAbs * g.natAbs < 9 * K1.natAbs * K1.natAbs) := by omega
    simp [hnot_lt, hqr, hN_eq, hn_pos, hn_le, hfilt, hgcd1] at hpar
  rcases hor with h61 | h228
  · exact check_root 61 h61 hg_libre.1
  · exact check_root 228 h228 hg_libre.2

/-- **Motor 4:** Testigo entero exacto único del bloque `f1_08` (`j = 86`, `g = 56725`,
`K1 = 12455`, `L1 = 42680`, `N_* = 6839825`): satisface el sistema diofántico, la identidad
pitagórica y `pasaFiltrosN854`, pero queda doblemente excluido por `6034536 < N_*` y
`gcd(g, N_*) = 25 ≠ 1`. -/
theorem testigo_unico_y_necesidad_bloque_f1_08_975 :
    let j : ℕ := 86
    let g : ℤ := 56725
    let K1 : ℤ := 12455
    let L1 : ℤ := 42680
    let N_star : ℤ := 6839825
    (77 ≤ j ∧ j ≤ 87) ∧
    g.natAbs = (83521 + (2 * j + 1) * (2 * j + 1)) / 2 ∧
    g ^ 2 = (289 : ℤ) ^ 2 * 173 ^ 2 + 26796 ^ 2 ∧
    K1 ^ 2 + L1 ^ 2 = 289 * N_star ∧
    9 * K1 ^ 2 + L1 ^ 2 = g ^ 2 ∧
    pasaFiltrosN854 N_star.toNat = true ∧
    6034536 < N_star ∧
    Nat.gcd g.natAbs N_star.toNat = 25 ∧
    ¬ Nat.Coprime g.natAbs N_star.toNat := by
  refine ⟨by norm_num, by decide, by norm_num, by norm_num, by norm_num, by decide,
    by norm_num, by decide, ?_⟩
  intro hcop
  have h : Nat.gcd (56725 : ℤ).natAbs (6839825 : ℤ).toNat = 1 := hcop.gcd_eq_one
  have h25 : Nat.gcd (56725 : ℤ).natAbs (6839825 : ℤ).toNat = 25 := by decide
  rw [h25] at h
  omega

/-- **Teorema Maestro #975:** conjunción certificada de `f1_08`, la identidad pitagórica
universal de la Fórmula 1, el levantamiento de Hensel `mod 289`, la exclusión diofántica
del bloque `77 ≤ j ≤ 87` en `1 ≤ N_* ≤ 6,034,536` y la caracterización del testigo único `j = 86`. -/
theorem teorema_975_maestro :
    f1Libre 77 11 = true ∧
    (∀ j : ℕ, 77 ≤ j → j ≤ 87 →
      ∀ N_star g K1 L1 : ℤ,
        g.natAbs = (83521 + (2 * j + 1) * (2 * j + 1)) / 2 →
        1 ≤ N_star → N_star ≤ 6034536 →
        pasaFiltrosN854 N_star.toNat = true →
        Nat.Coprime g.natAbs N_star.toNat →
        K1 ^ 2 + L1 ^ 2 = 289 * N_star →
        9 * K1 ^ 2 + L1 ^ 2 = g ^ 2 →
        False) ∧
    (Nat.gcd (56725 : ℤ).natAbs (6839825 : ℤ).toNat = 25 ∧
      (12455 : ℤ) ^ 2 + 42680 ^ 2 = 289 * 6839825 ∧
      9 * (12455 : ℤ) ^ 2 + 42680 ^ 2 = 56725 ^ 2) := by
  refine ⟨f1_08, ?_, ?_⟩
  · intro j hj1 hj2 N_star g K1 L1 hg hN1 hN2 hfilt hcop h1 h2
    exact exclusion_diofantica_bloque_f1_08_975 j hj1 hj2 N_star g K1 L1 hg hN1 hN2 hfilt hcop h1 h2
  · exact ⟨by decide, by norm_num, by norm_num⟩

#print axioms f1_08
#print axioms identidad_pitagorica_y_paridad_f1_975
#print axioms mod289_raices_K_de_g_975
#print axioms exclusion_diofantica_bloque_f1_08_975
#print axioms testigo_unico_y_necesidad_bloque_f1_08_975
#print axioms teorema_975_maestro

end CuadradosMagicos3x3.Nivel3.Seccion8_55.CierreAislado6M
