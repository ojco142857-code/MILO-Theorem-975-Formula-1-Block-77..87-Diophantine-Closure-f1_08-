# Teorema #975 de MILO (`f1_08`) — Cierre diofántico del bloque `77 ≤ j ≤ 87` de la Fórmula 1 en la franja aislada `N_* ≤ 6,034,536`

## Español

### Descripción científica

Este paquete autocontenido documenta y verifica formalmente el **Teorema #975** del Índice Maestro de MILO (`f1_08`, Sección `8.55`, `FORMAL_N3/CierreAislado6M_8_55.lean`, línea 212) dentro del programa sobre el cuadrado mágico $3 \times 3$ de nueve cuadrados perfectos estrictamente positivos ($9/9$, $+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, ocho sumas mágicas iguales y primitividad).

En el Nivel 3 ($\omega(E) = 3$), el sector $17 \mid m_G$ con $\neg\operatorname{IsSquare}(N_* \bmod 17)$ se reduce en toda la franja $1 \le N_* \le 6\,034\,536$ al punto aislado $k_1 = t = m_0 = 1$ ($F = m_G = 289$, Sección 8.53), gobernado por las ecuaciones acopladas
$$K_1^2 + L_1^2 = 289 N_*, \qquad 9 K_1^2 + L_1^2 = g^2, \qquad g^2 = 289^2 z^2 + \tilde{u}^2,$$
bajo `pasaFiltrosN854`, $17 \nmid g$ y $\gcd(|g|, N_*) = 1$ (Sección 8.29). La parametrización completa de la Sección 8.55 clasifica $|g|$ en dos fórmulas finitas; la **Fórmula 1** ($g_1(j) = (83\,521 + (2j+1)^2)/2$, $0 \le j \le 203$) se particiona en $20$ bloques verificables en el kernel puro de Lean 4. El Teorema `#975` (`f1_08`) certifica el octavo bloque ($77 \le j \le 87$, $11$ índices consecutivos).

### Resultados certificados en este paquete

1. **Extracto puro (`Teorema975BloqueF108.lean`):** `f1_08 : f1Libre 77 11 = true` probado mediante `by decide` con **0 axiomas**, `0 sorry` y sin `native_decide`.
2. **Motor 1 (`identidad_pitagorica_y_paridad_f1_975`):** terna pitagórica universal $g_1(j)^2 = 289^2 (2j+1)^2 + \tilde{u}_1(j)^2$, ley de paridad $g_1(j) \equiv 1 \pmod 4$, y en el bloque $77 \le j \le 87$: $53\,773 \le g_1(j) \le 57\,073$ y $17 \nmid g_1(j)$.
3. **Motor 2 (`mod289_raices_K_de_g_975`):** levantamiento de Hensel módulo $289$: si $17 \nmid g$ y $289 \mid (g^2 - 8 K^2)$, entonces $K \equiv 61 g \pmod{289}$ o $K \equiv 228 g \pmod{289}$.
4. **Motor 3 (`exclusion_diofantica_bloque_f1_08_975`):** puente diofántico completo que deduce `False` desde `f1_08` para toda cuádrupla coprima $(N_*, g, K_1, L_1)$ con $77 \le j \le 87$ y $1 \le N_* \le 6\,034\,536$.
5. **Motor 4 (`testigo_unico_y_necesidad_bloque_f1_08_975`):** entre los $1\,408$ pares activos $(g, K_1)$ del bloque, exactamente $1\,407$ son eliminados por la criba cuadrática `pasaQR6M` de $15$ módulos, y el **único testigo entero exacto** es $j = 86$, $g = 56\,725$, $K_1 = 12\,455$, $L_1 = 42\,680$, $N_* = 6\,839\,825$, que satisface las tres ecuaciones y `pasaFiltrosN854`, pero falla doblemente por $N_* > 6\,034\,536$ y $\gcd(g, N_*) = 25 \neq 1$.
6. **Teorema Maestro (`teorema_975_maestro`):** conjunción certificada de `f1_08` y los cuatro motores estructurales.

### Alcance honesto

Este paquete cierra incondicionalmente el octavo bloque ($77 \le j \le 87$) de la Fórmula 1 en $1 \le N_* \le 6\,034\,536$ dentro del sector $17 \mid m_G$, $\neg\operatorname{IsSquare}(N_* \bmod 17)$ (contribuyendo al umbral certificado $N_* \ge 6\,034\,553$ de la Sección 8.55). No cierra por sí solo las franjas $N_* \ge 6\,034\,553$, las restantes ramas de $N_3$ ni el problema general $9/9$ con $\omega(E) \ge 4$.

### Verificación reproducible

- **Toolchain:** `leanprover/lean4:v4.36.0` + Mathlib `v4.36.0` (compilación serial `LEAN_NUM_THREADS=1`, `-j 1`, `EXIT_CODE_1 = 0`, `EXIT_CODE_2 = 0`, `0` errores, `0` advertencias, `0 sorry`, `0 sorryAx`, sin `native_decide`).
- **Aritmética exacta:** verificado independientemente con SymPy (`1,408` pares activos, `1,407` descartados por `pasaQR6M`, `1` testigo exacto en `j = 86` descartado por rango y por `gcd = 25`, `0` supervivientes coprimos).

---

## English

### Scientific Overview

This self-contained package documents and formally verifies **Theorem #975** of the MILO Master Index (`f1_08`, Section `8.55`, `FORMAL_N3/CierreAislado6M_8_55.lean`, line 212) within the strictly positive $3 \times 3$ magic square of squares problem ($9/9$, $+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, eight equal magic sums, primitivity).

At Level 3 ($\omega(E) = 3$), the sector $17 \mid m_G$ with $\neg\operatorname{IsSquare}(N_* \bmod 17)$ reduces throughout $1 \le N_* \le 6\,034\,536$ to the isolated point $k_1 = t = m_0 = 1$ ($F = m_G = 289$, Section 8.53), governed by
$$K_1^2 + L_1^2 = 289 N_*, \qquad 9 K_1^2 + L_1^2 = g^2, \qquad g^2 = 289^2 z^2 + \tilde{u}^2,$$
under `pasaFiltrosN854`, $17 \nmid g$, and $\gcd(|g|, N_*) = 1$ (Section 8.29). Section 8.55 partitions Formula 1 ($g_1(j) = (83\,521 + (2j+1)^2)/2$, $0 \le j \le 203$) into $20$ kernel-checkable blocks; Theorem `#975` (`f1_08`) certifies the eighth block ($77 \le j \le 87$, $11$ consecutive indices).

### Certified Results

1. **Pure Extract (`Teorema975BloqueF108.lean`):** `f1_08 : f1Libre 77 11 = true` proved via `by decide` with **0 axioms**, `0 sorry`, and no `native_decide`.
2. **Engine 1 (`identidad_pitagorica_y_paridad_f1_975`):** universal Pythagorean identity $g_1(j)^2 = 289^2 (2j+1)^2 + \tilde{u}_1(j)^2$, congruence $g_1(j) \equiv 1 \pmod 4$, and exact bounds $53\,773 \le g_1(j) \le 57\,073$ with $17 \nmid g_1(j)$ on $77 \le j \le 87$.
3. **Engine 2 (`mod289_raices_K_de_g_975`):** Hensel lifting modulo $289$: $17 \nmid g \land 289 \mid (g^2 - 8 K^2) \implies K \equiv 61g \text{ or } 228g \pmod{289}$.
4. **Engine 3 (`exclusion_diofantica_bloque_f1_08_975`):** full Diophantine bridge deriving `False` from `f1_08` for every coprime tuple $(N_*, g, K_1, L_1)$ in $77 \le j \le 87$ with $1 \le N_* \le 6\,034\,536$.
5. **Engine 4 (`testigo_unico_y_necesidad_bloque_f1_08_975`):** among all $1\,408$ active pairs $(g, K_1)$ in the block, $1\,407$ fail the 15-modulus quadratic sieve `pasaQR6M`, and the **unique exact integer witness** $(j, g, K_1, L_1, N_*) = (86, 56\,725, 12\,455, 42\,680, 6\,839\,825)$ satisfies all Diophantine equations and `pasaFiltrosN854`, yet fails doubly because $N_* > 6\,034\,536$ and $\gcd(g, N_*) = 25 \neq 1$.
6. **Master Theorem (`teorema_975_maestro`):** certified conjunction of `f1_08` and the structural engines.

### Honest Scope

This package unconditionally closes the eighth block ($77 \le j \le 87$) of Formula 1 on $1 \le N_* \le 6\,034\,536$ in the $17 \mid m_G$, $\neg\operatorname{IsSquare}(N_* \bmod 17)$ sector. The upper range $N_* \ge 6\,034\,553$, remaining open branches of $N_3$, and the general $9/9$ problem for $\omega(E) \ge 4$ remain open.

---

### Contenido del paquete (12 archivos exactos)

1. `Articulo_Cientifico_Teorema_975.pdf`
2. `Articulo_Cientifico_Teorema_975.tex`
3. `Demostracion_Completa_Teorema_975.pdf`
4. `Demostracion_Completa_Teorema_975.tex`
5. `README.md`
6. `Teorema975BloqueF108.lean`
7. `Teorema975BloqueF108Verificado.lean`
8. `VERIFICACION_FINAL_LEAN.txt`
9. `verificacion_lean_registro.txt`
10. `lakefile.lean`
11. `lake-manifest.json`
12. `lean-toolchain`

**Autor / Author:** Guillermo Antonio Rojas Avilés — Proyecto MILO, Honda, Tolima, Colombia (`https://cuadradosmagicos3x3.com/`).
