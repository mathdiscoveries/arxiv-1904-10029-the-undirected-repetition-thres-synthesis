# Proof: Exponential growth at the Currie–Mol undirected repetition threshold

For every integer $k \ge 0$, let $\Sigma_k = \{0,\ldots,k-1\}$ and $D = \max(k-2,0)$. Write $\mathcal{W}_k$ for the set of right-infinite good words over $\Sigma_k$, indexed from zero. A word is good if it satisfies both of the following conditions.

1. **Condition 1.** The word is a threshold word. Whenever two equal or mutually reversed factors of length $a \ge 1$ start $p \ge a$ positions apart, $Da \le p$. Such a pair of arms forms an undirected power of exponent $1+a/p$.
2. **Condition 2.** No two length-$12$ factors are reversals of each other, even at overlapping or coincident starts.

For $n \ge 0$, let $P_k(n)$ count the distinct length-$n$ prefixes of words in $\mathcal{W}_k$.

For the construction, fix an integer $k \ge 22$ and set
$$
D = k - 2,\quad L = k - 1,\quad q = \lfloor k/3 \rfloor,\quad c = k - q,\quad
M = \lfloor (L - 3)/6 \rfloor = \lfloor (k - 4)/6 \rfloor,\quad m = M - 2,\quad B = cL.
$$
Since $k \ge 22$, we have $D \ge 20$, $L \ge 21$, $q \ge 7$, $c \ge 15$, $M \ge 3$, and $m \ge 1$. Write $L = 6M + s$, where $s \in \{3, 4, 5, 6, 7, 8\}$ is determined uniquely by $k \bmod 6$.

A *violation* of Condition 1 (undirected $\alpha_k^+$-freeness, where $\alpha_k = \frac{k-1}{k-2} = 1 + \frac{1}{D}$) in a word $w \in \Sigma_k^{\mathbb{N}}$ is a factor $xyx'$ with $x$ nonempty, $x' \in \{x, x^R\}$, arm length $a = |x| \ge 1$, and separation $p = |xy|$ satisfying
$$
a \le p < aD.
$$
Indeed, $1 + a/p > 1 + 1/D \iff p < aD$, and $y$ may be empty so $p = |xy| \ge |x| = a$.

### Proof architecture

The proof constructs an explicit map $\Phi_k : \{0, 1\}^{\mathbb{N}} \to \Sigma_k^{\mathbb{N}}$, $\mathbf{b} \mapsto w(\mathbf{b})$, driven by a register table printed row by row of width $L$, with $M$ disjoint exchange sites per row:

1. **Section 1 (Row-register machine and residue tables):** Defines the registers, row schedule, and exchange sites, and verifies disjointness and residue-class structure across all $k \bmod 6$ (including explicit hand verification of the boundary regime $m = 1$, $22 \le k \le 27$).
2. **Section 2 (Short-arm exclusion for arbitrary exchanges, Lemmas 1–3):** Proves that for *any* sequence of exchanges at the $M$ sites, every repeated letter has predecessor gap $L + d$ with $d \in S_j$ (Lemma 1), proves an explicit column-deletion isomorphism $\phi$ reducing the short-arm necessary condition from $k \ge 121$ to $k - 6$ (Lemma 2), and combines it with an exact finite check on $22 \le k \le 120$ to exclude all ordinary and reverse violations with $1 \le a \le 11$ for every $k \ge 22$ (Lemma 3).
3. **Section 3 (Fixed anchors, global reversal exclusion, and mod-$B$ synchronization, Lemmas 4–5):** Fixes $\lceil c/6 \rceil$ mobile registers $H$ and the non-site $A$-registers, proving symbolically for all $k \ge 22$ that Condition 2 (zero length-$12$ reversed pairs anywhere) holds and every ordinary match of length $a \ge 12$ has separation $p = dB$ for a positive integer $d$.
4. **Section 4 (Mod-$4$ and mod-$5$ clock columns, case split on $d$, and bit recovery, Lemmas 6–8):** Assigns two sites $j_4, j_5$ to deterministic period-$4$ and period-$5$ clock cycles, proves by an explicit $d = 1$ vs. $d \ge 2$ case split that any violation at separation $p = dB$ has $d = 20t$ ($t \ge 1$), proves exact bit recovery and prefix injectivity of $\Phi_k$, and reduces any violation at $p = 20tB$ to an equal pair of length $4mt$ at separation $20tF$ in the binary control sequence $\mathbf{b}$.
5. **Section 5 (Binary control counting, right-infinite extensions, and uniform entropy bounds, Lemmas 9–11):** Proves via an exact rational geometric-series bound (with exact slack $\frac{17}{130}$ at the smallest parameter $m = 1$) that admissible binary control sequences exist and have $E_b \ge (2 - 2^{-m})^b$ right-infinite extendible prefixes of length $b$, deduces $P_k(n) \ge (2 - 2^{-m})^{nF/B}$ for every $n \ge 1$ by submultiplicativity, and proves analytically that $h_k \ge \frac{\log_2(3/2)}{63}$ for all $k \ge 22$ and $\liminf_{k \to \infty} h_k \ge \frac{5}{36}$.
6. **Section 6 (Threshold corollary):** Derives the upper bound for $k \ge 22$ from the construction, proves the lower bound for $k \ge 4$ using arms of lengths one and two, and invokes the assumed threshold word for $4 \le k \le 21$ to complete the threshold proof.

The lemma numbers below are internal to the proof. The density calculation in Lemma 11 proves Statement 1, and the cutting argument before Lemma 10 proves Statement 2. Lemma 10 gives Statement 3, Lemmas 9(2) and 8 give Statement 4, and Lemmas 10 and 11 give Statement 5. Section 6 proves Statements 6, 7 and 8 in order.

---

## 1. The row-register machine and residue-class structure

Maintain $k$ registers storing a permutation of $\Sigma_k = \{0, 1, \dots, k - 1\}$:
- $q$ *stationary* registers $A_0, A_1, \dots, A_{q-1}$, initially holding $c, c+1, \dots, c+q-1 = k-1$ respectively;
- $c$ *mobile* registers $Z_z$ indexed by $z \in \mathbb{Z}/c\mathbb{Z}$, initially holding the least nonnegative representative of $z$ in $\{0, 1, \dots, c - 1\}$.

At every step, the only state mutations are pairwise transpositions of register contents, so the $k$ registers hold $k$ pairwise distinct letters of $\Sigma_k$ at all times.

For each row index $r = 0, 1, 2, \dots$ and each column $0 \le j < L$, define the scheduled register $\mathrm{reg}_k(r, j)$ by reducing all $Z$-subscripts modulo $c$:
$$
\mathrm{reg}_k(r, j) =
\begin{cases}
Z_{-1 - [k \equiv 1 \bmod 3] - r} & \text{if } j = 0, \\
A_i & \text{if } j = 3i + 1 \ (i \ge 0), \\
Z_{2i + 1 - r} & \text{if } j = 3i + 2 \ (i \ge 0), \\
Z_{2i - 2 - r} & \text{if } j = 3i \ (i \ge 1),
\end{cases}
$$
where $[k \equiv 1 \bmod 3] \in \{0, 1\}$ is the Iverson indicator.

Define the set of $M = \lfloor (L - 3)/6 \rfloor$ *exchange sites* by their first columns:
$$
J = \{6s - 2 : 1 \le s \le M\} = \{4, 10, \dots, 6M - 2\}.
$$
For $j = 6s - 2 \in J$, column $j = 3(2s - 1) + 1$ holds $A_{2s-1}$ and column $j + 2 = 6s = 3(2s)$ holds $Z_{4s - 2 - r}$. To produce row $r$:
1. For a chosen subset of sites $j \in J$ (specified arbitrarily in Section 2, and by deterministic clock rules plus binary control bits in Section 4), swap the contents of the two registers $\mathrm{reg}_k(r, j) = A_{2s-1}$ and $\mathrm{reg}_k(r, j + 2) = Z_{4s - 2 - r}$.
2. Print the current contents of $\mathrm{reg}_k(r, 0), \mathrm{reg}_k(r, 1), \dots, \mathrm{reg}_k(r, L - 1)$ in column order, and carry the updated register contents into row $r + 1$.

The infinite word $w \in \Sigma_k^{\mathbb{N}}$ is the concatenation of rows $r = 0, 1, 2, \dots$, so position $n = rL + j$ ($r \ge 0$, $0 \le j < L$) prints the post-exchange content of $\mathrm{reg}_k(r, j)$.

### Verification of row register lists and site disjointness

In every row $r$, the columns $3i + 1 < L$ satisfy $0 \le i \le q - 1$ in all three cases $k = 3q, 3q+1, 3q+2$ (since $3(q-1)+1 = 3q-2 \le L-1 < 3q+1$), so each $A_0, \dots, A_{q-1}$ occurs exactly once per row.

Deleting the $A$-columns and adding $r$ to each remaining $Z$-subscript modulo $c$, let $T_b = (1, 0, 3, 2, \dots, 2b-1, 2b-2)$ denote the concatenation of $b$ reversed adjacent pairs $(2i+1, 2i)$ for $0 \le i < b$. Direct range evaluation of $3i + 2 < L$ and $3i < L$ ($i \ge 1$) gives:

| Case | $L$ | $c$ | Shifted $Z$-list (columns $j \not\equiv 1 \pmod 3$) | Missing $Z$-residues (shifted by $+r$, mod $c$) | Duplicate in row? |
| :--- | :---: | :---: | :--- | :--- | :--- |
| $k = 3q$ | $3q - 1$ | $2q$ | $-1,\; T_{q-1}$ | $-2 \equiv 2q - 2$ | None |
| $k = 3q + 1$ | $3q$ | $2q + 1$ | $-2,\; T_{q-1},\; 2q - 1$ | $-3 \equiv 2q - 2$ and $-1 \equiv 2q$ | Columns $0$ and $L - 1$ both hold $Z_{2q-1-r}$ |
| $k = 3q + 2$ | $3q + 1$ | $2q + 2$ | $-1,\; T_q$ | $-2 \equiv 2q$ | None |

Since $4 \le 6s - 2 < 6s \le 6M \le L - 3 < L - 1$, the pairs $\{6s-2, 6s\}$ for $1 \le s \le M$ are pairwise disjoint and avoid both columns $0$ and $L - 1$. Hence no register participating in an exchange appears anywhere else in that row. Consequently, all exchanges in row $r$ commute (the order in which sites are executed within row $r$ is immaterial), and exchanging at site $j = 6s - 2$ genuinely trades the two printed letters at columns $j$ and $j + 2$.

---

## 2. Short arms ($1 \le a \le 11$) under arbitrary exchanges

In this section, the choice of which sites $j \in J$ exchange in each row $r \ge 0$ is completely arbitrary.

For each column $j \in \{0, \dots, L - 1\}$, define the shift set $S_j = S_{k, j} \subseteq \{-1, 0, 2, 3, 4\}$ as follows: start with the single baseline shift in the table below, and then adjoin $2$ to both $S_j$ and $S_{j+2}$ for every $j \in J = \{4, 10, \dots, 6M - 2\}$:

| Column $j$ | $k \equiv 0 \pmod 3$ | $k \equiv 1 \pmod 3$ | $k \equiv 2 \pmod 3$ |
| :--- | :---: | :---: | :---: |
| $j = 0$ | $\{3\}$ | $\{4\}$ | $\{2\}$ |
| $j = 3$ | $\{3\}$ | $\{4\}$ | $\{3\}$ |
| $j = 3i,\; i \ge 2$ | $\{4\}$ | $\{4\}$ | $\{4\}$ |
| $j = 3i + 1,\; i \ge 0$ | $\{0\}$ | $\{0\}$ | $\{0\}$ |
| $j = 3i + 2,\; i \ge 0$ | $\{-1\}$ | $\{-1\}$ | $\{-1\}$ |

Note that for $j = 6s - 2 \in J$, column $j$ has $j \equiv 1 \pmod 3$ so $S_j = \{0, 2\}$, and column $j + 2 = 6s$ ($s \ge 1$) has $j + 2 = 3(2s)$ with $2s \ge 2$, so $S_{j+2} = \{2, 4\}$.

### Lemma 1 (Predecessor gap bound)
*Let $w$ be produced by the row-register machine with arbitrary exchanges at sites $J$. For every position $n = rL + j \ge 0$, if the letter $w_n$ has occurred strictly earlier in $w$ and $n_{\mathrm{prev}} < n$ is its immediately preceding occurrence, then*
$$
n - n_{\mathrm{prev}} = L + d \qquad \text{for some } d \in S_j.
$$
*In particular, every two occurrences of the same letter in $w$ are separated by at least $L - 1 = D$ positions.*

*Proof.* Every register changes its content only during the exchange step immediately before a row prints that register, and no exchanged register occurs twice in the same row. Thus the letter printed at $(r, j)$ after an unexchanged step has been sitting undisturbed in $\mathrm{reg}_k(r, j)$ since the immediately preceding printed occurrence of $\mathrm{reg}_k(r, j)$ (if any); after an exchange at site $j_0 \in J$, the letter printed at $(r, j_0)$ comes from the previous printed occurrence of $\mathrm{reg}_k(r, j_0 + 2)$, and the letter printed at $(r, j_0 + 2)$ comes from the previous printed occurrence of $\mathrm{reg}_k(r, j_0)$. Because all $k$ registers hold pairwise distinct letters at every moment, a letter has an earlier occurrence in $w$ if and only if the corresponding source register was printed earlier, and $n_{\mathrm{prev}}$ is that source register's immediately preceding printed position. We verify each column using the shifted $Z$-lists of Section 1:

1. **Unexchanged $j = 3i + 1$ ($A_i$):** Previously printed at $(r - 1, j)$ if $r \ge 1$ (no predecessor if $r = 0$). Gap: $L + 0$.
2. **Unexchanged $j = 3i + 2$ ($Z_{2i+1-r}$):**
   - If $j < L - 1$: in row $r - 1$ we seek $u - (r - 1) \equiv 2i + 1 - r \pmod c$, i.e. $u \equiv 2i \pmod c$, which occurs at column $3(i+1) = 3i + 3 = j + 1 \le L - 1$. Gap (for $r \ge 1$): $L + j - (j + 1) = L - 1$.
   - If $j = L - 1$: this occurs only when $k = 3q + 1$, $i = q - 1$, where $Z_{2q-1-r} = Z_{-2-r}$ was already printed at $(r, 0)$ in the same row. Gap: $(L - 1) - 0 = L - 1$.
3. **Unexchanged $j = 3i$ with $i \ge 2$ ($Z_{2i-2-r}$):** In row $r - 1$ we seek $u \equiv 2i - 3 = 2(i - 2) + 1 \pmod c$, which occurs at column $3(i - 2) + 2 = 3i - 4 = j - 4 \ge 2$. Gap (for $r \ge 1$): $L + j - (j - 4) = L + 4$.
4. **Unexchanged $j = 3$ ($Z_{-r}$):** In row $r - 1$ we seek $u \equiv -1 \pmod c$.
   - For $k = 3q$ and $k = 3q + 2$: $u = -1$ occurs at $(r - 1, 0)$. Gap (for $r \ge 1$): $L + 3$.
   - For $k = 3q + 1$: $u \equiv -1$ is absent from row $r - 1$ (so if $r = 1$, this letter has no predecessor in row $0$). For $r \ge 2$, in row $r - 2$ we seek $u \equiv -2 \equiv 2q - 1 \pmod{2q+1}$, whose last occurrence is $(r - 2, L - 1)$. Gap: $2L + 3 - (L - 1) = L + 4$.
5. **Unexchanged $j = 0$ ($Z_{-1-[k\equiv 1\bmod 3]-r}$):** In row $r - 1$ we seek $u \equiv -2, -3, -2 \pmod c$ for $k \equiv 0, 1, 2 \pmod 3$, which is absent in all three cases (so for $r \le 1$, no predecessor exists). For $r \ge 2$, in row $r - 2$ we seek $u \equiv -3, -4, -3 \pmod c$:
   - $k = 3q$: $-3 \equiv 2q - 3 = 2(q-2)+1$ occurs at $(r-2, 3q-4) = (r-2, L-3)$. Gap: $2L - (L - 3) = L + 3$.
   - $k = 3q + 1$: $-4 \equiv 2q - 3 = 2(q-2)+1$ occurs at $(r-2, 3q-4) = (r-2, L-4)$. Gap: $2L - (L - 4) = L + 4$.
   - $k = 3q + 2$: $-3 \equiv 2q - 1 = 2(q-1)+1$ occurs at $(r-2, 3q-1) = (r-2, L-2)$. Gap: $2L - (L - 2) = L + 2$.
6. **Exchanged site $j \in J$ ($A_{2s-1}$ at $j$, $Z_{4s-2-r}$ at $j + 2 = 6s$):** For $r = 0$, neither register appeared earlier in row $0$, so neither letter has a predecessor. For $r \ge 1$:
   - The letter printed at $(r, j)$ comes from $Z_{4s-2-r}$, whose previous occurrence by case 3 was $(r - 1, (j + 2) - 4) = (r - 1, j - 2)$. Gap: $L + j - (j - 2) = L + 2$.
   - The letter printed at $(r, j + 2)$ comes from $A_{2s-1}$, whose previous occurrence by case 1 was $(r - 1, j)$. Gap: $L + (j + 2) - j = L + 2$.

In every case $n - n_{\mathrm{prev}} = L + d$ with $d \in S_j \subseteq \{-1, 0, 2, 3, 4\}$, so $n - n_{\mathrm{prev}} \ge L - 1 = D$. $\square$

### Necessary condition for short-arm violations

Define finite offset sets $R_b(j) = R_{k, b}(j) \subseteq \mathbb{Z}$ for $b \ge 0$ and $j \in \mathbb{Z}/L\mathbb{Z}$ recursively by
$$
R_0(j) = \{0\}, \qquad
R_b(j) = \bigcup_{d \in S_j} \{\, d + u : u \in R_{b-1}((j - d) \bmod L) \,\}.
$$
By induction on $b$ using Lemma 1, the distance from a position in column $j$ back to the $b$-th earlier occurrence of its letter lies in $bL + R_b(j)$, and $R_b(j) \subseteq [-b, 4b]$ because $S_c \subseteq [-1, 4]$ for all $c$.

Suppose $w$ contains a violation with arm length $1 \le a \le 11$, orientation $\epsilon \in \{0, 1\}$ ($\epsilon = 0$ ordinary, $\epsilon = 1$ reverse), separation $p \in [a, aD)$, and second arm starting at column $j \in \{0, \dots, L - 1\}$. For each $0 \le i < a$, the $i$-th position of the second arm (at column $(j + i) \bmod L$) matches the position at distance
$$
m_i = p + \epsilon(2i - a + 1).
$$
Since $p \ge a$ and $0 \le i \le a - 1$, we have $m_i \ge a - (a - 1) = 1$, and since $p \le aD - 1$ and $a \le 11 < 22 \le k$,
$$
m_i \le (aD - 1) + (a - 1) = aD + a - 2 < aD + (k - 2) = (a + 1)D.
$$
Because every step back to an earlier occurrence of the same letter has length at least $D$, the matched occurrence at distance $m_i$ must be the $b_i$-th earlier occurrence for some $1 \le b_i \le a$. Setting $U_a(j) = \bigcup_{b=1}^{a} (bL + R_b(j))$, a necessary condition for a violation of length $a \in \{1, \dots, 11\}$ at column $j$ and orientation $\epsilon$ is therefore
$$
[a, aD) \ \cap\ \bigcap_{i=0}^{a-1} \big(U_a((j + i) \bmod L) - \epsilon(2i - a + 1)\big) \ \ne\ \varnothing. \tag{1}
$$

### Residue-class decomposition of the shift table and the $k \to k - 6$ isomorphism

Write $L = 6M + s$ with $s \in \{3, 4, 5, 6, 7, 8\}$ (so $k = 6M + s + 1$). Partition the cyclic column set $\{0, 1, \dots, L - 1\}$ into:
- **Head** $\{0, 1, 2, 3\}$ (4 columns),
- **Periodic interior blocks** $G_r = \{6r - 2, 6r - 1, 6r, 6r + 1, 6r + 2, 6r + 3\}$ for $1 \le r \le M - 1$ ($M - 1$ blocks of $6$ columns each, covering $\{4, 5, \dots, 6M - 3\}$),
- **Tail** $\{6M - 2, 6M - 1, \dots, 6M + s - 1\}$ ($s + 2$ columns, where $5 \le s + 2 \le 10$).

Every interior block $G_r$ ($1 \le r \le M - 1$) has the **exact same** $6$-tuple of shift sets, independent of $k$ and $r$:
$$
\big(S_{6r-2},\, S_{6r-1},\, S_{6r},\, S_{6r+1},\, S_{6r+2},\, S_{6r+3}\big)
= \big(\{0, 2\},\, \{-1\},\, \{2, 4\},\, \{0\},\, \{-1\},\, \{4\}\big).
$$
The head and tail shift sets depend **only on $k \bmod 6$** (i.e., on $s \in \{3, 4, 5, 6, 7, 8\}$), as tabulated completely below:

| $k \bmod 6$ | $s$ | $k \bmod 3$ | Head $(S_0, S_1, S_2, S_3)$ | Tail $(S_{6M-2}, \dots, S_{6M+s-1})$ | Tail length |
| :---: | :---: | :---: | :--- | :--- | :---: |
| $4$ | $3$ | $1$ | $(\{4\}, \{0\}, \{-1\}, \{4\})$ | $(\{0,2\}, \{-1\}, \{2,4\}, \{0\}, \{-1\})$ | $5$ |
| $5$ | $4$ | $2$ | $(\{2\}, \{0\}, \{-1\}, \{3\})$ | $(\{0,2\}, \{-1\}, \{2,4\}, \{0\}, \{-1\}, \{4\})$ | $6$ |
| $0$ | $5$ | $0$ | $(\{3\}, \{0\}, \{-1\}, \{3\})$ | $(\{0,2\}, \{-1\}, \{2,4\}, \{0\}, \{-1\}, \{4\}, \{0\})$ | $7$ |
| $1$ | $6$ | $1$ | $(\{4\}, \{0\}, \{-1\}, \{4\})$ | $(\{0,2\}, \{-1\}, \{2,4\}, \{0\}, \{-1\}, \{4\}, \{0\}, \{-1\})$ | $8$ |
| $2$ | $7$ | $2$ | $(\{2\}, \{0\}, \{-1\}, \{3\})$ | $(\{0,2\}, \{-1\}, \{2,4\}, \{0\}, \{-1\}, \{4\}, \{0\}, \{-1\}, \{4\})$ | $9$ |
| $3$ | $8$ | $0$ | $(\{3\}, \{0\}, \{-1\}, \{3\})$ | $(\{0,2\}, \{-1\}, \{2,4\}, \{0\}, \{-1\}, \{4\}, \{0\}, \{-1\}, \{4\}, \{0\})$ | $10$ |

### Lemma 2 (Symbolic reduction from $k \ge 121$ to $k - 6$)
*If $k \ge 121$ (so $L \ge 120$) and the necessary condition (1) holds for $k$ with some $a \in \{1, \dots, 11\}$, $\epsilon \in \{0, 1\}$, and $j \in \{0, \dots, L - 1\}$, then (1) also holds for $k' = k - 6$ (width $L' = L - 6 \ge 114$) with the same $a$ and $\epsilon$.*

*Proof.* Suppose $p \in [a, aD)$ witnesses (1) for $k$. For each $0 \le i < a$, write $m_i = p + \epsilon(2i - a + 1) = b_i L + u_i$ with $1 \le b_i \le a \le 11$ and $u_i \in R_{b_i}((j + i) \bmod L) \subseteq [-11, 44]$, realized by a valid $b_i$-step walk on the cyclic shift graph starting at $(j + i) \bmod L$ with steps $d_{i,1}, \dots, d_{i,b_i} \in [-1, 4]$ summing to $u_i$.

1. **Common row count $b$:** For any $0 \le i, i' < a$, we have $|m_i - m_{i'}| = \epsilon |2(i - i')| \le 2(a - 1) \le 20$ and $|u_i - u_{i'}| \le 44 - (-11) = 55$. If $b_i \ne b_{i'}$, then $|m_i - m_{i'}| \ge L - 55 \ge 120 - 55 = 65 > 20$, a contradiction. Thus $b_0 = b_1 = \dots = b_{a-1} = b$ for a single integer $b \in \{1, \dots, a\}$. Write $p = bL + v$. Taking $i = 0$ gives $v = u_0 + \epsilon(a - 1) \ge -11$, and taking $i = a - 1$ gives $v = u_{a-1} - \epsilon(a - 1) \le 44$, so $-11 \le v \le 44$.

2. **Existence of an untouched interior block $G_{r^*}$:** Lift all $a$ walks to $\mathbb{Z}$ by setting $x_{i,0} = j + i$ and $x_{i,t} = x_{i,t-1} - d_{i,t}$ for $1 \le t \le b$. Because $d_{i,t} \in [-1, 4]$ and $b \le a \le 11$, every vertex of every lifted walk satisfies
$$
j - 44 \le (j + i) - 4b \le x_{i,t} \le (j + a - 1) + b \le j + 2a - 1 \le j + 21.
$$
Thus all walk vertices and all starting columns lie in the integer interval $I_{\mathrm{used}} = [j - 44, j + 21]$ of $66$ consecutive integers. Since $L \ge 120$, the reduction $I_{\mathrm{used}} \bmod L$ leaves a complementary contiguous cyclic arc $U \subseteq \mathbb{Z}/L\mathbb{Z}$ of length $L - 66 \ge 54$ completely disjoint from all walk vertices.

The head and tail together form one contiguous cyclic arc $H_{\mathrm{ht}} = \{6M - 2, \dots, L - 1, 0, 1, 2, 3\}$ of length $4 + (s + 2) = s + 6 \le 14$. Removing $H_{\mathrm{ht}}$ from $U$ leaves at most two contiguous intervals inside $\bigcup_{r=1}^{M-1} G_r = \{4, 5, \dots, 6M - 3\}$ whose total length is at least $54 - 14 = 40$. Hence the longer interval has length at least $20$. Any contiguous interval of $11$ or more integers inside $\{4, \dots, 6M - 3\}$ contains at least one entire $6$-column block $G_{r^*}$ (even if its leftmost point is $6r - 1$, omitting the start of $G_r$, it still covers $G_{r+1} = \{6r + 4, \dots, 6r + 9\}$ in $11$ steps). Choose such a block $G_{r^*} \subseteq U \setminus H_{\mathrm{ht}}$ ($1 \le r^* \le M - 1$).

3. **Explicit column-deletion isomorphism $\phi$:** Set $k' = k - 6$, $L' = L - 6 \ge 114$, $D' = L' - 1$, and $M' = M - 1$. Since $k' \equiv k \pmod 6$, both $k' \bmod 3$ and $s$ are unchanged. Define the bijection $\phi : \{0, \dots, L - 1\} \setminus G_{r^*} \to \{0, \dots, L' - 1\}$ by
$$
\phi(c) =
\begin{cases}
c & \text{if } 0 \le c < 6r^* - 2, \\
c - 6 & \text{if } 6r^* + 3 < c < L.
\end{cases}
$$
By the residue-class table above, $\phi$ maps the head identically onto the head for $k'$, maps $G_r$ onto $G'_r$ for $r < r^*$, maps $G_r$ onto $G'_{r-1}$ for $r^* < r \le M - 1$, and maps the tail identically onto the tail for $k'$. Therefore $S_{k', \phi(c)} = S_{k, c}$ for every $c \notin G_{r^*}$.

Moreover, for any $c, c' \in \{0, \dots, L - 1\} \setminus G_{r^*}$ with $c' \equiv c - d \pmod L$ and $|d| \le 4$: since $|G_{r^*}| = 6 > 4$, the short cyclic step from $c$ to $c'$ cannot cross the $6$-column gap $G_{r^*}$ (it may wrap around column $0$, where $c' = c - d + L$ maps to $\phi(c') = c - d + L - 6 = \phi(c) - d + L'$). Hence
$$
\phi\big((c - d) \bmod L\big) = \big(\phi(c) - d\big) \bmod L'
$$
for every step $d_{i,t} \in [-1, 4]$ of every walk, and likewise $\phi((j + i) \bmod L) = (j' + i) \bmod L'$ for all $0 \le i < a$, where $j' = \phi(j \bmod L)$ (as $1 < 6$).

4. **Transfer of the witness $p'$:** Applying $\phi$ to every vertex of the $i$-th walk produces a valid $b$-step walk in the shift graph for $k'$, starting at $(j' + i) \bmod L'$, with the exact same step sequence $(d_{i,1}, \dots, d_{i,b})$ and offset sum $u_i$. Therefore $bL' + u_i \in U_{k', a}((j' + i) \bmod L')$ for all $0 \le i < a$. Set $p' = bL' + v$. Then $p' + \epsilon(2i - a + 1) = bL' + u_i$ for all $0 \le i < a$. Finally, verify $p' \in [a, aD')$:
- Lower bound: $p' = bL' + v \ge L' - 11 \ge 114 - 11 = 103 > 11 \ge a$.
- Upper bound: we know $p = bL + v < aD = a(L - 1)$, i.e. $v < (a - b)L - a$. If $b = a$, this reads $v < -a$, giving $p' = aL' + v < a(L' - 1) = aD'$. If $b \le a - 1$, then $(a - b)L' - a \ge L' - 11 \ge 103 > 44 \ge v$, so again $p' = bL' + v < a(L' - 1) = aD'$.

Thus $p'$ witnesses (1) for $k' = k - 6$. $\square$

### Lemma 3 (Complete short-arm exclusion for all $k \ge 22$)
*For every integer $k \ge 22$, under arbitrary exchanges at sites $J$, the produced word $w$ has no ordinary or reverse violation with arm length $1 \le a \le 11$.*

*Proof.* An exhaustive exact bitmask computation inside the Lean development (`UndirectedThreshold/Rows.lean`, `rows`, proved sound in `UndirectedThreshold/Correct.lean`, `finite_exclusion`) evaluates the recurrence for $U_{11}(j)$ and verifies by kernel reduction that the intersection in (1) is empty for all $k \in \{22, 23, \dots, 120\}$, all $a \in \{1, \dots, 11\}$, all $j \in \{0, \dots, k - 2\}$, and both $\epsilon \in \{0, 1\}$ — a total of $22 \sum_{L=21}^{119} L = 152{,}460$ intersections. In this bitmask encoding (`UndirectedThreshold/Masks.lean` and `UndirectedThreshold/Rows.lean`), bit $u$ of the integer mask for residue $j$ encodes membership of $u \in \{0\} \cup U_{11}(j)$, for every arm length $a$: initializing with bit $0$ set and taking eleven times the bitwise OR of the shifted predecessor masks over $d \in S_j$ together with bit $0$ computes $\{0\} \cup U_{11}(j)$ inductively; bit $0$ cannot cause a false match because $m_i = p + \epsilon(2i - a + 1) \ge 1$. The test is still the one with $U_a(j)$ in (1), because $U_{11}(j)$ and $U_a(j)$ have the same elements among the tested distances. Every tested distance is some $m_i$, and $m_i < (a + 1)D$ by the bound above. Every step back has length at least $D$ (Lemma 1), so a walk of more than $a$ steps has length at least $(a + 1)D$ and cannot reach a tested distance. Aligning bit $m$ to $p = m - \epsilon(2i - a + 1)$ and intersecting with the window representing $[a, aD) \cap \mathbb{Z}$ yields $0$ for every one of the $152{,}460$ intersections.

For $k \ge 121$, repeated application of Lemma 2 reduces any witness of (1) to some $k' \in \{115, 116, 117, 118, 119, 120\}$, contradicting the finite check. Hence (1) is empty for all $k \ge 22$, excluding all violations with $1 \le a \le 11$. $\square$

---

## 3. Fixed anchors, global reversal exclusion, and mod-$B$ synchronization

We now permanently forbid exchanges involving a subset $H \subseteq \mathbb{Z}/c\mathbb{Z}$ of mobile registers. Define
$$
H =
\begin{cases}
\{\, 1 + 6t : t \ge 0,\; 1 + 6t < c \,\} & \text{if } c \not\equiv 1 \pmod 6, \\
\{\, 1 + 6t : t \ge 0,\; 1 + 6t < c \,\} \cup \{c - 2\} & \text{if } c \equiv 1 \pmod 6.
\end{cases}
$$

### Residue-class verification for $H$ across all $c \bmod 6$ ($c \ge 15$)

Write $c = 6t + r$ with $0 \le r \le 5$ and $c \ge 15$ (so $t \ge 2$, and $t \ge 3$ when $r \le 2$):

| $c \bmod 6$ | $H$ | $|H|$ | Divisibility by $3$ | Gaps in $\mathbb{Z}/c\mathbb{Z}$ (ending with wrap to $1$) | Max cyclic gap |
| :---: | :--- | :---: | :--- | :--- | :---: |
| $0$ | $\{1, 7, \dots, 6t - 5\}$ | $t = \lceil c/6 \rceil$ | all $\equiv 1 \pmod 3$ | $6, \dots, 6,\; 6$ | $6$ |
| $1$ | $\{1, 7, \dots, 6t - 5,\; 6t - 1\}$ | $t + 1 = \lceil c/6 \rceil$ | $\equiv 1$ or $2 \pmod 3$ | $6, \dots, 6,\; 4,\; 3$ | $6$ |
| $2$ | $\{1, 7, \dots, 6t + 1\}$ | $t + 1 = \lceil c/6 \rceil$ | all $\equiv 1 \pmod 3$ | $6, \dots, 6,\; 2$ | $6$ |
| $3$ | $\{1, 7, \dots, 6t + 1\}$ | $t + 1 = \lceil c/6 \rceil$ | all $\equiv 1 \pmod 3$ | $6, \dots, 6,\; 3$ | $6$ |
| $4$ | $\{1, 7, \dots, 6t + 1\}$ | $t + 1 = \lceil c/6 \rceil$ | all $\equiv 1 \pmod 3$ | $6, \dots, 6,\; 4$ | $6$ |
| $5$ | $\{1, 7, \dots, 6t + 1\}$ | $t + 1 = \lceil c/6 \rceil$ | all $\equiv 1 \pmod 3$ | $6, \dots, 6,\; 5$ | $6$ |

Thus in every case $|H| = \lceil c/6 \rceil$, no element of $H$ is divisible by $3$, and every $6$ consecutive residues modulo $c$ intersect $H$.

Whenever a site rule never exchanges any register $Z_z$ with $z \in H$:
- Each $Z_z$ ($z \in H$) holds its initial letter $z$ permanently, and because all $k$ registers always hold pairwise distinct letters, the letter $z$ appears at position $(r, j)$ if and only if $\mathrm{reg}_k(r, j) = Z_z$.
- Likewise, every stationary register $A_i$ whose column $j = 3i + 1$ lies outside $J$ is never exchanged, so its initial letter $c + i$ appears at position $(r, j')$ if and only if $j' = j$. Call these the *fixed $A$-columns*.

### Lemma 4 (Fixed $A$-columns and global length-$12$ reversal exclusion)
*Suppose no $Z_z$ with $z \in H$ is exchanged (exchanges occur only at sites in $J$). Then for every integer $k \ge 22$:*
1. *Every $6$ consecutive positions of $w$ contain at least one fixed $A$-letter.*
2. *Condition 2 holds: for every length-$12$ factor $u$ of $w$, the reversal $u^R$ does not occur anywhere in $w$ (including at the position of $u$ itself). In particular, $w$ contains no reverse match of length $a \ge 12$.*
3. *Every ordinary match in $w$ of length $a \ge 6$ (in particular, $a \ge 12$) has separation $p$ divisible by $L$.*

*Proof.* The $A$-columns are $3i + 1$ ($0 \le i < q$), and $J = \{4, 10, \dots, 6M - 2\}$. Hence the fixed $A$-columns include $1, 7, 13, \dots, 6M + 1$ (since $6M + 1 \le 6M + s - 2 = L - 2$), together with the tail fixed $A$-columns determined by $s = L - 6M \in \{3, 4, 5, 6, 7, 8\}$:

| $s = L - 6M$ | Tail fixed $A$-columns $> 6M + 1$ | Cyclic gaps from $6M + 1$ wrapping around $L$ to $1$ | Max gap |
| :---: | :--- | :--- | :---: |
| $3$ | none | $3$ | $6$ |
| $4$ | none | $4$ | $6$ |
| $5$ | $6M + 4$ | $3,\; 2$ | $6$ |
| $6$ | $6M + 4$ | $3,\; 3$ | $6$ |
| $7$ | $6M + 4$ | $3,\; 4$ | $6$ |
| $8$ | $6M + 4,\; 6M + 7$ | $3,\; 3,\; 2$ | $6$ |

Between consecutive fixed $A$-columns up to $6M + 1$ every gap is $6$, and across the wrap every gap is in $\{2, 3, 4\}$. Hence every gap between consecutive fixed $A$-columns in $\mathbb{Z}/L\mathbb{Z}$ lies in $\{2, 3, 4, 6\}$, proving (1).

For (2), let $u$ be any length-$12$ factor of $w$. Splitting $u$ into its first $6$ and last $6$ positions, (1) guarantees at least two fixed $A$-letters inside $u$, hence two *consecutive* fixed $A$-letters $a_1, a_2$ at positions $t_1 < t_2$ with $g = t_2 - t_1 \in \{2, 3, 4, 6\}$ and unique columns $j_1, j_2$ satisfying $j_2 - j_1 \equiv g \pmod L$. If $u^R$ occurred anywhere in $w$, then inside $u^R$ the letter $a_2$ would precede $a_1$ by $g$ positions, forcing $j_1 - j_2 \equiv g \pmod L$. Adding the two congruences yields $2g \equiv 0 \pmod L$, impossible because $4 \le 2g \le 12 < 21 \le L$. Taking any length-$12$ prefix of a longer factor excludes all reverse matches of length $a \ge 12$.

For (3), an ordinary match of length $a \ge 6$ contains a fixed $A$-letter by (1); since that letter occurs only in a single column modulo $L$, the separation $p$ satisfies $L \mid p$. $\square$

### Lemma 5 (Fixed $Z$-anchor in every $12$ positions and mod-$B$ synchronization)
*Under the hypothesis of Lemma 4, every $12$ consecutive positions of $w$ contain at least one fixed $Z$-letter $z \in H$. Consequently, every ordinary match in $w$ of length $a \ge 12$ has separation $p = dB$ for a positive integer $d$.*

*Proof.* Consider the infinite stream $X$ obtained by deleting all $A$-positions from $w$ and lifting the $Z$-subscripts of row $r$ to integers by adding $r(c - 1)$ (note $r(c - 1) \equiv -r \pmod c$) to the shifted $Z$-lists of Section 1:
- For $k = 3q$ ($c - 1 = 2q - 1$): row $r$ contributes the singleton $r(2q - 1) - 1$ at column $0$, followed at columns $(3i + 2, 3i + 3)$ ($0 \le i \le q - 2$) by the $q - 1$ reversed adjacent pairs $(r(2q - 1) + 2i + 1,\; r(2q - 1) + 2i)$ covering $[r(2q - 1),\, r(2q - 1) + 2q - 3]$, followed at column $0$ of row $r + 1$ by $(r + 1)(2q - 1) - 1 = r(2q - 1) + 2q - 2$. Thus $X$ is the sequence of all integers $\ge -1$ partitioned into disjoint singletons (at column $0$ of each row) and reversed adjacent pairs $(r(2q - 1) + 2i + 1,\; r(2q - 1) + 2i)$ (at columns $(3i + 2, 3i + 3)$; because $2q - 1$ is odd, the parity of the pair entries alternates with $r \bmod 2$ — for example, at $k = 24$, $q = 8$, row $1$ begins with $14, 16, 15$, so its first reversed adjacent pair is $(16, 15)$).
- For $k = 3q + 2$ ($c - 1 = 2q + 1$): row $r$ contributes the singleton $r(2q + 1) - 1$ at column $0$, followed at columns $(3i + 2, 3i + 3)$ ($0 \le i \le q - 1$) by the $q$ reversed adjacent pairs $(r(2q + 1) + 2i + 1,\; r(2q + 1) + 2i)$ covering $[r(2q + 1),\, r(2q + 1) + 2q - 1]$, followed at column $0$ of row $r + 1$ by $(r + 1)(2q + 1) - 1 = r(2q + 1) + 2q$. Again $X$ is the sequence of all integers $\ge -1$ partitioned into disjoint singletons (at column $0$ of each row) and reversed adjacent pairs $(r(2q + 1) + 2i + 1,\; r(2q + 1) + 2i)$ (at columns $(3i + 2, 3i + 3)$, with parity depending on $r \bmod 2$).
- For $k = 3q + 1$ ($c - 1 = 2q$): row $r$ contributes $r(2q) + [-2, (1, 0), \dots, (2q-3, 2q-4), 2q-1]$, followed at column $0$ of row $r + 1$ by $(r+1)(2q) - 2 = r(2q) + 2q - 2$, and then $(r(2q) + 2q + 1, r(2q) + 2q)$. Here the last entry $2q(r+1) - 1$ of row $r$ and the first entry $2q(r+1) - 2$ of row $r + 1$ form one more reversed adjacent pair! Thus $X$ is the suffix starting at $-2$ (the second element of the pair $(-1, -2)$) of the permutation of $\mathbb{Z}$ that reverses every disjoint adjacent pair $\{(2t, 2t+1)\}_{t \in \mathbb{Z}}$.

In all three cases, $X$ is a suffix of a permutation of $\mathbb{Z}$ formed by partitioning $\mathbb{Z}$ into disjoint blocks of size $1$ or $2$ and reversing each $2$-block. Therefore:
- any $8$ consecutive entries of $X$ lose at most their first entry (if it is the second half of a cut $2$-block) and at most their last entry (if it is the first half of a cut $2$-block), leaving a union of complete consecutive blocks of size at least $8 - 2 = 6$, i.e. at least $6$ consecutive integers;
- any $7$ consecutive entries of $X$ whose leftmost entry is *not* the second half of a cut $2$-block contain at least $7 - 1 = 6$ consecutive integers.

Now let $W$ be any $12$ consecutive positions in $w$. Within a row, consecutive $A$-positions are $3$ apart; across a row boundary (from column $3q - 2$ of row $r$ to column $1$ of row $r + 1$), their distance is $L + 1 - (3q - 2) = 2, 3, 4$ for $k = 3q, 3q+1, 3q+2$ respectively.
- If $k \in \{3q+1, 3q+2\}$, every gap between consecutive $A$-positions is at least $3$, so $W$ contains at most $4$ $A$-positions (since $4$ gaps span at least $12 > 11$), hence at least $12 - 4 = 8$ mobile entries, hence $6$ consecutive integers in $X$.
- If $k = 3q$, since $L \ge 21 > 12$, at most one row boundary (gap $2$) falls in $W$. If $W$ has at most $4$ $A$-positions, it has at least $8$ mobile entries and we are done. Otherwise $W$ has $5$ $A$-positions, whose $4$ gaps sum to at least $3 + 3 + 3 + 2 = 11$; thus equality holds, so $W$ begins and ends at $A$-positions. The first mobile entry in $W$ immediately follows an $A$-column $3i + 1$: either column $3i + 2$ (for $i \le q - 2$, the *first* entry of a reversed pair) or column $0$ of the next row (for $i = q - 1$, a singleton). In neither case is it the second half of a cut $2$-block, so the $7$ mobile entries in $W$ still contain at least $6$ consecutive integers in $X$.

Reducing those $6$ consecutive integers modulo $c$ yields $6$ consecutive residues in $\mathbb{Z}/c\mathbb{Z}$, which meet $H$ because the maximum cyclic gap of $H$ is $6$. Thus $W$ contains a fixed $Z$-letter $z \in H$.

Finally, let an ordinary match of length $a \ge 12$ have separation $p$. By Lemma 4(3), $p = d_0 L$ for a positive integer $d_0$, so the two matched arms occupy identical columns. By the preceding paragraph, the first arm contains a fixed $Z$-letter $z \in H$ at some position $(r_1, j)$, matched at $(r_1 + d_0, j)$. Since column $j$ holds register $Z_{u(j) - r \bmod c}$ for a constant $u(j)$ depending only on $j$ and $k$, and $z$ is printed only by $Z_z$, we have $u(j) - (r_1 + d_0) \equiv u(j) - r_1 \pmod c$, hence $c \mid d_0$. Writing $d_0 = dc$ gives $p = dcL = dB$. $\square$

---

## 4. Clock columns, arm-length case split, and binary control encoding

### Partitioning $\mathbb{Z}/c\mathbb{Z}$ into $H, C_4, C_5, V$

The number of elements in $\{0, 1, \dots, c - 1\}$ not divisible by $3$ is $c - \lceil c/3 \rceil = \lfloor 2c/3 \rfloor$. Because $H$ contains no multiple of $3$ and $|H| = \lceil c/6 \rceil$, the number of non-multiples of $3$ outside $H$ is
$$
\Delta(c) = \lfloor 2c/3 \rfloor - \lceil c/6 \rceil.
$$
Since $\Delta(c + 6) = \Delta(c) + 4 - 1 = \Delta(c) + 3$ and for $c \in \{15, 16, 17, 18, 19, 20\}$ we have $\Delta(c) = 7, 7, 8, 9, 8, 9$ respectively, it follows by induction in steps of $6$ that $\Delta(c) \ge 7$ for every $c \ge 15$.

Let $C_4$ consist of the $3$ smallest integers in $\{0, \dots, c - 1\} \setminus H$ not divisible by $3$, let $C_5$ consist of the next $4$ smallest, and set
$$
V = (\mathbb{Z}/c\mathbb{Z}) \setminus (H \cup C_4 \cup C_5).
$$
Then $H, C_4, C_5, V$ partition $\mathbb{Z}/c\mathbb{Z}$ with
$$
|V| = c - \lceil c/6 \rceil - 7,
$$
and $V$ contains every multiple of $3$ in $\{0, 1, \dots, c - 1\}$. In particular:
- $|V| \ge \lceil c/3 \rceil \ge c/3$ (and $|V| \ge 5$ since $c \ge 15$);
- since the largest multiple of $3$ in $\{0, \dots, c - 1\}$ is $3\lfloor (c - 1)/3 \rfloor \ge c - 3$, the cyclic wrap gap back to $0$ is $c - 3\lfloor (c - 1)/3 \rfloor \in \{1, 2, 3\}$, so **every $3$ consecutive residues in $\mathbb{Z}/c\mathbb{Z}$ contain at least one element of $V$**.

### Choosing the two clock sites and defining $\Phi_k : \{0, 1\}^{\mathbb{N}} \to \Sigma_k^{\mathbb{N}}$

Select two clock sites in $J = \{6s - 2 : 1 \le s \le M\}$:
$$
j_4 = 4, \qquad j_5 = 4 + 6\lfloor (L + 6)/12 \rfloor.
$$
Check symbolically that $j_4, j_5 \in J$ and $j_4 < j_5$ for all $k \ge 22$: since $L = 6M + s$ with $3 \le s \le 8$ and $M \ge 3$, we have $L + 6 \ge 27 \ge 12$ and $L + 6 \le 6M + 14 < 12M$ (as $6M \ge 18 > 14$), so $1 \le \lfloor (L + 6)/12 \rfloor \le M - 1$. Thus $j_4 = 6(1) - 2$ and $j_5 = 6(1 + \lfloor (L+6)/12 \rfloor) - 2$ are two distinct sites in $J$.

Let $J_{\mathrm{data}} = J \setminus \{j_4, j_5\}$ be the remaining $m = M - 2 \ge 1$ *data sites*. Given any infinite binary sequence $\mathbf{b} = b_0 b_1 b_2 \cdots \in \{0, 1\}^{\mathbb{N}}$, define the infinite word $w(\mathbf{b}) = \Phi_k(\mathbf{b}) \in \Sigma_k^{\mathbb{N}}$ by running the row-register machine of Section 1 with the following exchange rule at row $r \ge 0$ and site $j \in J$ (writing $z \in \mathbb{Z}/c\mathbb{Z}$ for the mobile subscript of $\mathrm{reg}_k(r, j + 2)$):
- **Clock site $j_4$:** exchange iff $z \in C_4$.
- **Clock site $j_5$:** exchange iff $z \in C_5$.
- **Data site $j \in J_{\mathrm{data}}$:** if $z \in V$, consume the next unused bit $b$ from $\mathbf{b}$ (in row-major order: increasing $r$, and within each row increasing $j \in J_{\mathrm{data}}$) and exchange iff $b = 1$; if $z \notin V$, do not exchange.

Notice that no register $Z_z$ with $z \in H$ is ever exchanged, so Lemmas 1–5 apply to $w(\mathbf{b})$ for every $\mathbf{b} \in \{0, 1\}^{\mathbb{N}}$.

### Hand check of the boundary regime $m = 1$ ($22 \le k \le 27$, including $k = 22, 23$)

For $m = 1$ ($M = 3$, $J = \{4, 10, 16\}$), the $6$ values $k = 22, \dots, 27$ cover one complete residue period modulo $6$ and exhaust every case with $m = 1$:

| $k$ | $k \bmod 6$ | $L$ | $c$ | $s$ | $j_4, j_5$ | $J_{\mathrm{data}}$ | $\max(g, L-g)$ | $a_{\min}(k,1)$ | $a_{\min}(k,2)$ | $H$ | $C_4$ | $C_5$ | $|V|$ | $F$ | $B$ |
| :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :-: | :--- | :--- | :--- | :-: | :-: | :-: |
| $22$ | $4$ | $21$ | $15$ | $3$ | $4, 16$ | $\{10\}$ | $12 \le 15$ | $16 > 15$ | $32 > 21$ | $\{1,7,13\}$ | $\{2,4,5\}$ | $\{8,10,11,14\}$ | $5$ | $5$ | $315$ |
| $23$ | $5$ | $22$ | $16$ | $4$ | $4, 16$ | $\{10\}$ | $12 \le 16$ | $17 > 16$ | $34 > 22$ | $\{1,7,13\}$ | $\{2,4,5\}$ | $\{8,10,11,14\}$ | $6$ | $6$ | $352$ |
| $24$ | $0$ | $23$ | $16$ | $5$ | $4, 16$ | $\{10\}$ | $12 \le 16$ | $17 > 16$ | $34 > 23$ | $\{1,7,13\}$ | $\{2,4,5\}$ | $\{8,10,11,14\}$ | $6$ | $6$ | $368$ |
| $25$ | $1$ | $24$ | $17$ | $6$ | $4, 16$ | $\{10\}$ | $12 \le 17$ | $18 > 17$ | $36 > 24$ | $\{1,7,13\}$ | $\{2,4,5\}$ | $\{8,10,11,14\}$ | $7$ | $7$ | $408$ |
| $26$ | $2$ | $25$ | $18$ | $7$ | $4, 16$ | $\{10\}$ | $13 \le 18$ | $19 > 18$ | $38 > 25$ | $\{1,7,13\}$ | $\{2,4,5\}$ | $\{8,10,11,14\}$ | $8$ | $8$ | $450$ |
| $27$ | $3$ | $26$ | $18$ | $8$ | $4, 16$ | $\{10\}$ | $14 \le 18$ | $19 > 18$ | $38 > 26$ | $\{1,7,13\}$ | $\{2,4,5\}$ | $\{8,10,11,14\}$ | $8$ | $8$ | $468$ |

Explicit hand check of row $0$ at the two smallest cases $k = 22$ and $k = 23$:
- **$k = 22$ ($q = 7, c = 15, L = 21$):** Row $0$ registers are $(Z_{13}, A_0, Z_1, Z_0, A_1, Z_3, Z_2, A_2, Z_5, Z_4, A_3, Z_7, Z_6, A_4, Z_9, Z_8, A_5, Z_{11}, Z_{10}, A_6, Z_{13})$. Duplicate $Z_{13}$ is at columns $0$ and $20$, completely disjoint from $J = \{4, 10, 16\}$ (sites $(4,6), (10,12), (16,18)$). Fixed $A$-columns are $\{1, 7, 13, 19\}$ (cyclic gaps $6, 6, 6, 3$). Clock $j_4 = 4$ pairs $A_1$ with $Z_{2-r}$; clock $j_5 = 16$ pairs $A_5$ with $Z_{10-r}$; data site $10$ pairs $A_3$ with $Z_{6-r}$ and reads bits when $6 - r \bmod 15 \in V = \{0, 3, 6, 9, 12\}$.
- **$k = 23$ ($q = 7, c = 16, L = 22$):** Row $0$ registers are $(Z_{15}, A_0, Z_1, Z_0, A_1, Z_3, Z_2, A_2, Z_5, Z_4, A_3, Z_7, Z_6, A_4, Z_9, Z_8, A_5, Z_{11}, Z_{10}, A_6, Z_{13}, Z_{12})$. All $22$ registers in row $0$ are distinct (missing $Z_{14}$). Fixed $A$-columns are $\{1, 7, 13, 19\}$ (cyclic gaps $6, 6, 6, 4$). Data site $10$ reads bits when $6 - r \bmod 16 \in V = \{0, 3, 6, 9, 12, 15\}$.
- Note also the smallest case with $c \equiv 1 \pmod 6$: $k = 28$ ($L = 27, c = 19, M = 4, m = 2$), where $H = \{1, 7, 13, 17\}$ (adjoining $c - 2 = 17$), $C_4 = \{2, 4, 5\}$, $C_5 = \{8, 10, 11, 14\}$, $V = \{0, 3, 6, 9, 12, 15, 16, 18\}$ ($|V| = 8 \ge \lceil 19/3 \rceil = 7$).

### Lemma 6 (Clock periods and exact $d = 1$ vs. $d \ge 2$ case split)
*For every $k \ge 22$ and every $\mathbf{b} \in \{0, 1\}^{\mathbb{N}}$:*
1. *For $h \in \{4, 5\}$, every row $r \ge 0$, and every integer $d \ge 1$, the letters of $w(\mathbf{b})$ at $(r, j_h)$ and $(r + dc, j_h)$ (separated by $dB$ positions) coincide if and only if $h \mid d$.*
2. *Every violation in $w(\mathbf{b})$ has ordinary orientation, arm length $a \ge 12$, and separation $p = 20tB$ for some integer $t \ge 1$.*

*Proof.*
**(1)** Fix $h \in \{4, 5\}$ and write $j_h = 6s_h - 2$ (stationary register $A_{2s_h-1}$). Because $H, C_4, C_5, V$ are pairwise disjoint, each mobile register $Z_z$ with $z \in C_h$ is exchanged *only* at site $j_h$, and $A_{2s_h-1}$ is accessed *only* at column $j_h$. Thus the $h$ registers $\mathcal{R}_h = \{A_{2s_h-1}\} \cup \{Z_z : z \in C_h\}$ form a closed subsystem holding $h$ pairwise distinct letters.

Fix any row $r \ge 0$, and consider the contents of $\mathcal{R}_h$ immediately *after* row $r$'s exchanges (when $(r, j_h)$ is printed). Over the next $c$ rows $r + 1, r + 2, \dots, r + c$, the mobile subscript $(4s_h - 2 - r') \bmod c$ at column $j_h + 2$ visits each residue in $\mathbb{Z}/c\mathbb{Z}$ exactly once, hence visits the $h - 1$ elements of $C_h$ in a fixed order $z_1, z_2, \dots, z_{h-1}$ (depending only on $r \bmod c$). Swapping $A_{2s_h-1}$ successively with $Z_{z_1}, Z_{z_2}, \dots, Z_{z_{h-1}}$ sends the content of $A_{2s_h-1}$ to $Z_{z_1}$, the content of $Z_{z_i}$ to $Z_{z_{i+1}}$ ($1 \le i \le h - 2$), and the content of $Z_{z_{h-1}}$ to $A_{2s_h-1}$. This is a single $h$-cycle $\pi_r$ on $\mathcal{R}_h$. Each subsequent block of $c$ rows applies the exact same $h$-cycle $\pi_r$. Hence immediately after row $r + dc$'s exchanges (when $(r + dc, j_h)$ is printed), the content of $A_{2s_h-1}$ is obtained by applying $\pi_r^d$ to the state after row $r$'s exchanges. Because the $h$ letters in $\mathcal{R}_h$ are distinct and $\pi_r$ is an $h$-cycle, the letter at $(r + dc, j_h)$ equals the letter at $(r, j_h)$ if and only if $h \mid d$.

**(2)** By Lemma 3, any violation has $a \ge 12$. By Lemma 4(2), it cannot be a reverse match, so it is ordinary. By Lemma 5, its separation is $p = dB = dcL$ for some integer $d \ge 1$. Since $p < aD$, the arm length satisfies
$$
a \ \ge\ a_{\min}(k, d) := \left\lfloor \frac{dcL}{D} \right\rfloor + 1 \ >\ \frac{dcL}{D}.
$$
Let $g = j_5 - j_4 = 6\lfloor (L + 6)/12 \rfloor$. Since $\frac{L - 5}{12} \le \lfloor \frac{L + 6}{12} \rfloor \le \frac{L + 6}{12}$, we have $\frac{L - 5}{2} \le g \le \frac{L + 6}{2}$, so both cyclic gaps between $j_4$ and $j_5$ in $\mathbb{Z}/L\mathbb{Z}$ satisfy
$$
\max(g, L - g) \ \le\ \frac{L}{2} + 3.
$$
Since $c = k - \lfloor k/3 \rfloor \ge \frac{2k}{3} = \frac{2(L + 1)}{3}$ and $L \ge 21$,
$$
c - \left(\frac{L}{2} + 3\right) \ \ge\ \frac{2L + 2}{3} - \frac{L}{2} - 3 = \frac{L - 14}{6} \ \ge\ \frac{7}{6} > 1,
$$
and hence $\max(g, L - g) \le c - 1 < c$ symbolically for all $k \ge 22$. We now split into two exhaustive cases:

- **Case $d = 1$:** Here $a \ge a_{\min}(k, 1) > \frac{cL}{D} = c \cdot \frac{k - 1}{k - 2} > c$, so $a \ge c + 1 > \max(g, L - g)$. Between $j_4$ and $j_5$ in cyclic order modulo $L$, the two open arcs have lengths $g - 1$ and $L - g - 1$, both strictly smaller than $\max(g, L - g) < a$. Consequently, the $a$ consecutive columns occupied by the arm cannot avoid both $j_4$ and $j_5$: the arm meets **at least one** of $j_4$ or $j_5$. For whichever $h \in \{4, 5\}$ is met, matching at separation $1 \cdot B$ forces $h \mid 1$ by part (1), which is impossible since neither $4$ nor $5$ divides $1$. Thus $d = 1$ cannot occur.
- **Case $d \ge 2$:** Symbolically for every $k \ge 22$, using $L > D$ and $c \ge 2k/3$,
$$
a \ \ge\ a_{\min}(k, d) \ >\ \frac{dcL}{D} \ \ge\ 2c \cdot \frac{k - 1}{k - 2} \ >\ 2c \ \ge\ \frac{4k}{3} \ >\ k - 1 = L,
$$
where the final inequality holds because $\frac{4k}{3} - (k - 1) = \frac{k}{3} + 1 > 0$. Since $a > L$ (so $a \ge L + 1$), the $a$ consecutive positions of the arm visit **every** column $0, 1, \dots, L - 1$ at least once, and in particular meet **both** $j_4$ and $j_5$. By part (1), matching at separation $dB$ forces both $4 \mid d$ and $5 \mid d$, hence $\operatorname{lcm}(4, 5) = 20 \mid d$, i.e. $d = 20t$ for an integer $t \ge 1$. $\square$

### Lemma 7 (Bit density, exact bit recovery, and prefix injectivity of $\Phi_k$)
*For every $k \ge 22$:*
1. *The set of bit-reading positions $n = rL + j$ ($j \in J_{\mathrm{data}}$ and $(4s_j - 2 - r) \bmod c \in V$, where $j = 6s_j - 2$) is periodic in $n$ with period $B = cL$, and every $B$ consecutive positions of $w(\mathbf{b})$ contain exactly $F = m|V| = m(c - \lceil c/6 \rceil - 7)$ bit-reading positions.*
2. *For any bit-reading position $n = rL + j$ ($j = 6s_j - 2 \in J_{\mathrm{data}}$), the bit $b$ consumed at position $n$ is uniquely determined by $w(\mathbf{b})$ via*
$$
b = 1 \iff
\begin{cases}
w_n \ne w_{n - L} & \text{if } r \ge 1, \\
w_n \ne c + 2s_j - 1 & \text{if } r = 0.
\end{cases}
$$
3. *For every integer $u \ge 1$, the first $uF$ bits of $\mathbf{b}$ are uniquely determined by the length-$uB$ prefix of $w(\mathbf{b})$. In particular, if $\mathbf{b}, \mathbf{b}' \in \{0, 1\}^{\mathbb{N}}$ differ in their first $uF$ bits, then $w(\mathbf{b})$ and $w(\mathbf{b}')$ have distinct length-$uB$ prefixes.*

*Proof.*
**(1)** Whether position $n = rL + j$ reads a bit depends only on $(r \bmod c, j)$, which is determined by $n \bmod cL = n \bmod B$. Over one full block of $c$ consecutive rows, each of the $m$ data sites $j \in J_{\mathrm{data}}$ cycles through all $c$ residues in $\mathbb{Z}/c\mathbb{Z}$ once, hitting $V$ exactly $|V|$ times. Hence every $B$ consecutive positions contain exactly $m|V| = F$ bit-reading positions.

**(2)** At a data site $j = 6s_j - 2 \in J_{\mathrm{data}}$, the stationary register $A_{2s_j - 1}$ is touched only at column $j$. Immediately before row $r$'s exchanges, $A_{2s_j - 1}$ holds its initial letter $c + 2s_j - 1$ if $r = 0$, and holds $w_{n - L}$ (the letter printed at $(r - 1, j)$) if $r \ge 1$. Because all $k$ registers hold pairwise distinct letters before row $r$'s exchanges, swapping $A_{2s_j - 1}$ with $Z_z$ changes the content of $A_{2s_j - 1}$ if and only if the swap occurs, i.e. if and only if $b = 1$.

**(3)** By (1), the first $uB$ positions of $w(\mathbf{b})$ contain exactly the first $uF$ bit-reading positions. For each such position $n < uB$, if $r = 0$ then $n < L \le uB$, and if $r \ge 1$ then both $n$ and $n - L$ lie in $\{0, \dots, uB - 1\}$. By (2), every one of the first $uF$ bits of $\mathbf{b}$ is computed solely from $w(\mathbf{b})[0..uB - 1]$, establishing injectivity on prefixes. $\square$

### Lemma 8 (Reduction of long violations to forbidden pairs in $\mathbf{b}$)
*Call a binary sequence $\mathbf{b} \in \{0, 1\}^{\mathbb{N}}$ (or finite binary word) **admissible** if for every integer $t \ge 1$, it contains no two equal factors of length $\ell_t = 4mt$ whose starts are at distance $s_t = 20tF$. If $\mathbf{b} \in \{0, 1\}^{\mathbb{N}}$ is admissible, then $w(\mathbf{b}) \in \mathcal{W}_k$ (it is an infinite undirected $\alpha_k^+$-free word satisfying both Conditions 1 and 2).*

*Proof.* Condition 2 holds for every $\mathbf{b}$ by Lemma 4(2). Suppose for contradiction that $w(\mathbf{b})$ has a violation of Condition 1. By Lemma 6(2), the violation is ordinary with separation $p = 20tB$ ($t \ge 1$) and arm length $a > 20tB/D = 20tcL/D$, so $w[n_0 .. n_0 + a - 1] = w[n_0 + p .. n_0 + p + a - 1]$ for some $n_0 \ge 0$.

Discard the first $L$ positions of each arm and set $I = [n_0 + L,\, n_0 + a - 1]$. Since $c \ge 2k/3 > 2(k - 2)/3 = 2D/3$, we have $\frac{20tc}{D} > \frac{40}{3} t$, and for every integer $t \ge 1$,
$$
\frac{40}{3} t - 1 - 12t = \frac{4}{3} t - 1 \ge \frac{1}{3} > 0.
$$
Therefore
$$
|I| = a - L > \left(\frac{20tc}{D} - 1\right) L > 12tL.
$$
Because $|I| > 12tL$, for every data site $j \in J_{\mathrm{data}}$ the interval $I$ contains at least $12t$ consecutive occurrences $(r_0, j), (r_0 + 1, j), \dots, (r_0 + 12t - 1, j)$ in consecutive rows. Their mobile subscripts $(4s_j - 2 - r) \bmod c$ form $12t$ consecutive residues modulo $c$, which partition into $4t$ disjoint blocks of $3$ consecutive residues. Since every $3$ consecutive residues modulo $c$ meet $V$, each of the $m$ data sites has at least $4t$ bit-reading positions inside $I$. Summing over the $m$ disjoint data sites, $I$ contains at least $4mt = \ell_t$ bit-reading positions.

Since bit-reading positions are consumed in increasing order of linear position $n$, the first $\ell_t = 4mt$ bit-reading positions in $I$ correspond to a contiguous factor $\mathbf{b}[q .. q + \ell_t - 1]$ of $\mathbf{b}$. For each such bit-reading position $n \in I$:
- $n \ge n_0 + L \ge L$ (so $r \ge 1$), and both $n, n - L$ lie inside the first arm $[n_0, n_0 + a - 1]$;
- $n + p$ is also a bit-reading position (as $B \mid p$), with bit index shifted by exactly $20tF = s_t$ (by Lemma 7(1)), and both $n + p, n + p - L$ lie inside the second arm $[n_0 + p, n_0 + p + a - 1]$.

By the arm equality, $w_n = w_{n+p}$ and $w_{n-L} = w_{n+p-L}$. By Lemma 7(2), the bit consumed at $n$ equals the bit consumed at $n + p$. Thus $\mathbf{b}[q .. q + \ell_t - 1] = \mathbf{b}[q + s_t .. q + s_t + \ell_t - 1]$, contradicting admissibility of $\mathbf{b}$. Hence $w(\mathbf{b}) \in \mathcal{W}_k$. $\square$

---

## 5. Binary control counting, right-infinite extensions, and entropy bounds

### Lemma 9 (Exponential counting of admissible binary words and right-infinite extensions)
*Fix $k \ge 22$ (so $m \ge 1$, $|V| \ge 5$, $F = m|V| \ge 5m$), and set $\beta = 2 - 2^{-m}$. Let $\mathcal{A}_n \subseteq \{0, 1\}^n$ be the set of admissible binary words of length $n$, with $N_n = |\mathcal{A}_n|$, and let $\mathcal{E}_b \subseteq \mathcal{A}_b$ be the set of length-$b$ binary words that occur as prefixes of at least one infinite admissible sequence $\mathbf{b} \in \{0, 1\}^{\mathbb{N}}$, with $E_b = |\mathcal{E}_b|$. Then:*
1. *$N_n \ge \beta N_{n-1}$ for every $n \ge 1$, and hence $N_n \ge \beta^n$ for every $n \ge 0$.*
2. *$E_b \ge \beta^b$ for every $b \ge 1$. In particular, infinite admissible binary sequences exist.*

*Proof.*
**(1)** First observe that for every $t \ge 1$,
$$
s_t = 20tF = 20tm|V| \ge 100mt > 4mt = \ell_t.
$$
Set $N_0 = 1$. For any $n \ge 1$, appending $0$ or $1$ to each word in $\mathcal{A}_{n-1}$ yields $2N_{n-1}$ distinct words in $\{0, 1\}^n$. Any such extension $v \in \{0, 1\}^n \setminus \mathcal{A}_n$ has its length-$(n-1)$ prefix in $\mathcal{A}_{n-1}$, so $v$ must contain a forbidden pair for some $t \ge 1$ whose second copy ends at index $n - 1$: that is, $s_t + \ell_t \le n$ and $v[n - \ell_t .. n - 1] = v[n - s_t - \ell_t .. n - s_t - 1]$. Deleting the suffix of length $\ell_t$ leaves a word $u = v[0 .. n - \ell_t - 1] \in \mathcal{A}_{n - \ell_t}$. Because $s_t \ge \ell_t$, the interval $[n - s_t - \ell_t, n - s_t - 1]$ lies entirely inside $[0, n - \ell_t - 1]$, so $u$ uniquely determines the deleted suffix and hence uniquely determines $v$. Summing over all $t \ge 1$ with $s_t + \ell_t \le n$ yields the recurrence
$$
N_n \ \ge\ 2N_{n-1} - \sum_{\substack{t \ge 1 \\ s_t + \ell_t \le n}} N_{n - \ell_t}.
$$

We prove $N_n \ge \beta N_{n-1}$ for all $n \ge 1$ by strong induction on $n$. For $n = 1$, $s_1 + \ell_1 \ge 104 > 1$, so the sum is empty and $N_1 = 2 > \beta = \beta N_0$. For $n \ge 2$, assume $N_j \ge \beta N_{j-1}$ for all $1 \le j \le n - 1$ (so $N_{n-1} > 0$). For every $t \ge 1$ with $s_t + \ell_t \le n$, we have $n - \ell_t \ge s_t \ge 1$ and $\ell_t - 1 = 4mt - 1 \ge 3$, so iterating the induction hypothesis gives $N_{n-1} \ge \beta^{\ell_t - 1} N_{n - \ell_t}$, i.e. $N_{n - \ell_t} \le \beta^{1 - 4mt} N_{n-1}$. Substituting into the recurrence gives
$$
N_n \ \ge\ N_{n-1}\!\left(2 - \sum_{t=1}^{\infty} \beta^{1 - 4mt}\right)
= N_{n-1}\!\left(2 - \frac{\beta}{\beta^{4m} - 1}\right).
$$

We now certify the exact rational inequality $\frac{\beta}{\beta^{4m} - 1} < 2^{-m}$ for every integer $m \ge 1$. Since $m \ge 1$, we have $\frac{3}{2} \le \beta = 2 - 2^{-m} < 2$. In exact rational arithmetic,
$$
\left(\frac{3}{2}\right)^4 = \frac{81}{16} = 5 + \frac{1}{16} > 5,
$$
so $\beta^{4m} \ge (81/16)^m > 5^m$. Furthermore, $5^m - 1 \ge 2^{m+1}$ holds for every $m \ge 1$: at $m = 1$, $5^1 - 1 = 4 = 2^2$, and inductively $5^{m+1} - 1 = 5(5^m - 1) + 4 \ge 5 \cdot 2^{m+1} + 4 > 2^{m+2}$. Therefore, for every $m \ge 1$,
$$
\frac{\beta}{\beta^{4m} - 1} \ <\ \frac{2}{5^m - 1} \ \le\ \frac{2}{2^{m+1}} = 2^{-m}.
$$
Hence $2 - \frac{\beta}{\beta^{4m} - 1} > 2 - 2^{-m} = \beta$, completing the induction and yielding $N_n \ge \beta^n$ for all $n \ge 0$.

*Remark on exact rational slack.* At the smallest parameter $m = 1$ ($\beta = 3/2$), the exact rational ratio is
$$
\frac{\beta}{\beta^4 - 1} = \frac{3/2}{81/16 - 1} = \frac{24}{65} < \frac{1}{2},
$$
with exact positive slack $\frac{1}{2} - \frac{24}{65} = \frac{17}{130}$.

**(2)** Fix $b \ge 1$. For any non-extendible word $x \in \mathcal{A}_b \setminus \mathcal{E}_b$, consider the binary tree $T_x$ of all finite admissible words having $x$ as a prefix, ordered by prefix. If $T_x$ were infinite, then starting at $x$ we could inductively select at each step a child ($y0$ or $y1$) having infinitely many descendants in $T_x$, producing an infinite admissible sequence starting with $x$ and contradicting $x \notin \mathcal{E}_b$. Hence $T_x$ is finite, so there is an integer $L_x \ge b$ such that no admissible word of length exceeding $L_x$ begins with $x$.

Since $\mathcal{A}_b \setminus \mathcal{E}_b$ is finite, set $R = \max(\{b\} \cup \{L_x + 1 : x \in \mathcal{A}_b \setminus \mathcal{E}_b\})$. Then every admissible word of length $R$ starts with an element of $\mathcal{E}_b$. Now let $u \ge 1$ be any integer and take any $v \in \mathcal{A}_{ub + R}$. Factor $v = x_1 x_2 \cdots x_u y$ with $|x_1| = \dots = |x_u| = b$ and $|y| = R$. Because admissibility is closed under taking factors, for each $1 \le i \le u$ the length-$R$ prefix of $x_i x_{i+1} \cdots x_u y$ is an admissible word of length $R$ starting with $x_i$, so $x_i \in \mathcal{E}_b$. Since there are at most $2^R$ choices for $y$,
$$
\beta^{ub + R} \ \le\ N_{ub + R} \ \le\ E_b^u \cdot 2^R.
$$
Taking $u$-th roots gives $E_b \ge \beta^b (\beta/2)^{R/u}$. Letting $u \to \infty$, we obtain $E_b \ge \beta^b$. $\square$

### Cutting prefixes (Statement 2)

Here $k,n,v$ are arbitrary nonnegative integers. Every infinite suffix of a good word is good. Indeed, shifting the starts of any two factors in the suffix $w[n..\infty)$ forward by $n$ gives the same factors in $w$ with the same separation. Since $D=\max(k-2,0)$ depends only on $k$, a violation of either condition in the suffix would be a violation in $w$.

Cut a prefix counted by $P_k(n+v)$ into $xy$ with $|x|=n$ and $|y|=v$. If $w \in \mathcal{W}_k$ extends $xy$, then $x$ is a prefix of $w$ and $y$ is a prefix of $w[n..\infty)$. Concatenation recovers $xy$ from $(x,y)$, so the cut is injective and
$$
P_k(n+v) \le P_k(n)P_k(v).
$$
If $\mathcal{W}_k$ is nonempty, then $P_k(0)=1$ since the empty prefix is unique. Otherwise all the counts are zero, as for $k=0$ (no infinite word) and $k=1$ (the constant word has a length-$12$ palindrome). Thus equality holds whenever $n=0$ or $v=0$. $\square$

### Lemma 10 (Prefix lower bound for every $n \ge 1$ and existence of $h_k$)
*For every integer $k \ge 22$ and every integer $n \ge 1$,*
$$
P_k(n) \ \ge\ \big(2 - 2^{-m}\big)^{nF/B}.
$$
*Moreover, the limit $h_k = \lim_{n \to \infty} \frac{\log_2 P_k(n)}{n}$ exists and satisfies $h_k \ge \frac{F}{B}\log_2(2 - 2^{-m})$.*

*Proof.* For every integer $u \ge 1$, each element of $\mathcal{E}_{uF}$ extends to an infinite admissible sequence $\mathbf{b} \in \{0, 1\}^{\mathbb{N}}$, whose image $w(\mathbf{b})$ belongs to $\mathcal{W}_k$ by Lemma 8. By Lemma 7(3), distinct elements of $\mathcal{E}_{uF}$ produce distinct length-$uB$ prefixes of words in $\mathcal{W}_k$. Combined with Lemma 9(2), this gives
$$
P_k(uB) \ \ge\ E_{uF} \ \ge\ \beta^{uF} \qquad \text{for every } u \ge 1.
$$

By Statement 2 and induction on the multiplier $B$, $P_k(nB) \le P_k(n)^B$ for every $n \ge 1$. Taking $u = n$ above yields
$$
P_k(n)^B \ \ge\ P_k(nB) \ \ge\ \beta^{nF},
$$
and taking $B$-th roots gives $P_k(n) \ge \beta^{nF/B} = (2 - 2^{-m})^{nF/B}$ for every integer $n \ge 1$.

Finally, $a_n = \log_2 P_k(n) \ge 0$ is subadditive ($a_{n+n'} \le a_n + a_{n'}$). Let $\lambda = \inf_{n \ge 1} (a_n / n) \ge 0$. For any $\varepsilon > 0$, choose $q_0 \ge 1$ with $a_{q_0}/q_0 < \lambda + \varepsilon$; writing any $n \ge q_0$ as $n = t q_0 + r_0$ ($0 \le r_0 < q_0$) gives $a_n / n \le (t a_{q_0} + \max_{0 \le r < q_0} a_r) / n \to a_{q_0}/q_0 < \lambda + \varepsilon$ as $n \to \infty$ (with $a_0 := 0$). Thus $h_k = \lim_{n \to \infty} a_n / n = \lambda$ exists, and since $a_n / n \ge \frac{F}{B}\log_2 \beta$ for all $n \ge 1$, we obtain $h_k \ge \frac{F}{B}\log_2(2 - 2^{-m})$. $\square$

### Lemma 11 (Analytic uniform and asymptotic entropy bounds)
*For every integer $k \ge 22$,*
$$
h_k \ \ge\ \frac{F}{B}\log_2(2 - 2^{-m}) \ \ge\ \frac{\log_2(3/2)}{63},
\qquad\text{and}\qquad
\liminf_{k \to \infty} h_k \ \ge\ \frac{5}{36}.
$$

*Proof.* Write $\frac{F}{B} = \frac{m}{L} \cdot \frac{|V|}{c}$. We first establish the exact minimum $\min_{k \ge 22} \frac{F}{B} = \frac{1}{63}$ analytically:

1. Since $L = 6M + s = 6(m + 2) + s \le 6m + 20$ (as $s \in \{3, \dots, 8\}$), we have
$$
\frac{m}{L} \ \ge\ \frac{m}{6m + 20} = \frac{1}{6 + 20/m}.
$$
2. As proved in Section 4, $V$ contains every multiple of $3$ in $\{0, 1, \dots, c - 1\}$, so $|V| \ge \lceil c/3 \rceil \ge c/3$, giving $\frac{|V|}{c} \ge \frac{1}{3}$.
3. For **all $m \ge 2$** (i.e. $k \ge 28$), multiplying (1) and (2) gives
$$
\frac{F}{B} = \frac{m}{L} \cdot \frac{|V|}{c} \ \ge\ \frac{1}{3(6 + 20/m)} \ \ge\ \frac{1}{3(6 + 10)} = \frac{1}{48} \ >\ \frac{1}{63}.
$$
4. For **$m = 1$** ($M = \lfloor (k - 4)/6 \rfloor = 3$, i.e. $22 \le k \le 27$), evaluating $F/B = |V|/(cL)$ across all six values from the $m = 1$ table in Section 4 gives:
   - $k = 22$: $\frac{5}{15 \cdot 21} = \frac{5}{315} = \frac{1}{63}$,
   - $k = 23$: $\frac{6}{16 \cdot 22} = \frac{3}{176} > \frac{1}{63}$ ($3 \cdot 63 = 189 > 176$),
   - $k = 24$: $\frac{6}{16 \cdot 23} = \frac{3}{184} > \frac{1}{63}$ ($3 \cdot 63 = 189 > 184$),
   - $k = 25$: $\frac{7}{17 \cdot 24} = \frac{7}{408} > \frac{1}{63}$ ($7 \cdot 63 = 441 > 408$),
   - $k = 26$: $\frac{8}{18 \cdot 25} = \frac{4}{225} > \frac{1}{63}$ ($4 \cdot 63 = 252 > 225$),
   - $k = 27$: $\frac{8}{18 \cdot 26} = \frac{2}{117} > \frac{1}{63}$ ($2 \cdot 63 = 126 > 117$).

Hence $\frac{F}{B} \ge \frac{1}{63}$ for every integer $k \ge 22$, with exact minimum $\frac{5}{315} = \frac{1}{63}$ attained uniquely at $k = 22$. Since $m \ge 1$ also implies $2 - 2^{-m} \ge 3/2$ and hence $\log_2(2 - 2^{-m}) \ge \log_2(3/2)$, we conclude that for every integer $k \ge 22$,
$$
h_k \ \ge\ \frac{F}{B}\log_2(2 - 2^{-m}) \ \ge\ \frac{\log_2(3/2)}{63}.
$$

For the asymptotic lower bound as $k \to \infty$: $L = k - 1 \to \infty$, $c \ge 2k/3 \to \infty$, and $m = \lfloor (L - 3)/6 \rfloor - 2 \ge \frac{L - 20}{6} \to \infty$. Explicitly,
$$
\frac{m}{L} \ \ge\ \frac{1}{6} - \frac{10}{3L} \to \frac{1}{6},
\qquad
\frac{|V|}{c} = \frac{c - \lceil c/6 \rceil - 7}{c} \ \ge\ \frac{c - (c + 5)/6 - 7}{c} = \frac{5}{6} - \frac{47}{6c} \to \frac{5}{6},
$$
and $\log_2(2 - 2^{-m}) \to \log_2 2 = 1$. Therefore
$$
\liminf_{k \to \infty} h_k \ \ge\ \lim_{k \to \infty} \frac{F}{B}\log_2(2 - 2^{-m}) = \frac{1}{6} \cdot \frac{5}{6} \cdot 1 = \frac{5}{36}.
\qquad \square
$$

Since $B>0$, the minimum of $F/B$ above gives $B \le 63F$ with equality exactly at $k=22$ (Statement 1). Taking $h(k)=h_k$ for $k \ge 22$ and $h(k)=0$ otherwise gives the sequence in Statement 5 by Lemmas 10 and 11.

---

## 6. Proof of the Threshold Corollary

For $k \ge 4$, put $\alpha_k = (k-1)/(k-2)$. In this section $\mathcal{A}_k$ denotes the set of avoidable real exponents $r \in (1,2]$, those for which some right-infinite word over $\Sigma_k$ has every undirected power of exponent strictly less than $r$. Write $\mathrm{URT}(k)=\inf\mathcal{A}_k$.

### Upper bound (Statement 6)

For every integer $k \ge 22$, Lemma 9(2) and Lemma 8 produce an infinite word $w \in \mathcal{W}_k$, which is undirected $\alpha_k^+$-free for $\alpha_k = \frac{k - 1}{k - 2} \in (1, 2)$. For every real (or rational) $r \in (\alpha_k, 2]$, every undirected $r'$-power with rational exponent $r' \ge r$ satisfies $r' > \alpha_k$ and is therefore absent from $w$; hence $w$ is undirected $r$-free, so undirected $r$-powers are $k$-avoidable. Thus $(\alpha_k,2] \subseteq \mathcal{A}_k$, giving
$$
\mathrm{URT}(k) \ \le\ \inf(\alpha_k, 2] = \frac{k - 1}{k - 2} \qquad \text{for all } k \ge 22.
$$

### Lower bound (Statement 7)

We prove the lower bound of Currie and Mol (Theorem 6 of `arXiv:1904.10029v2`, Theorem 3 of `arXiv:2006.07474`). Fix $k \ge 4$ and suppose that some $r \in \mathcal{A}_k$ satisfies $r < \alpha_k$. In a word $w$ witnessing avoidability, every undirected power then satisfies $1+a/p < \alpha_k$, so $p > (k-2)a$.

With arms of length one this forces every window of $k-1$ consecutive letters to have distinct entries. For each $i \ge 0$, consider the window $w_i \cdots w_{i+k-2}$. The next letter $w_{i+k-1}$ differs from the last $k-2$ entries of this window. Assign the bit $b_i=1$ if it equals the outgoing letter $w_i$, and $b_i=0$ if it equals the unique missing letter. These exhaust the possibilities. Sliding the window one place leaves the missing letter unchanged for bit $1$ and makes $w_i$ the new missing letter for bit $0$.

Write $x=w_i$, $y=w_{i+1}$ and let $z$ be the letter missing from this window. The first two outgoing letters are $x$ and $y$. Consider three bit patterns starting at $i$.

- $11$ appends $xy$ starting at $i+k-1$, repeating $xy$ at distance $k-1$.
- $000$ appends $zxy$ starting at $i+k-1$, since the first two slides make $x$ and then $y$ missing. Thus $xy$ repeats at distance $k$.
- $010$ appends $zyx$ starting at $i+k-1$, since the second slide appends $y$ and leaves $x$ missing. Thus $yx$ occurs at distance $k$ from $xy$.

Each case gives arms of length two with $2 \le p \le k \le 2(k-2)$, a contradiction. Yet every five consecutive bits contain one of these patterns. In the absence of $11$, any $1$ among the middle three bits is flanked by zeros, giving $010$. If there is no such $1$, the middle three bits are $000$. This proves $\alpha_k \le r$ for every $r \in \mathcal{A}_k$. $\square$

### Threshold (Statement 8)

For $4 \le k \le 21$, assume as in Statement 8 that a right-infinite threshold word exists over $\Sigma_k$. Its powers have exponent at most $\alpha_k$, so it gives $(\alpha_k,2] \subseteq \mathcal{A}_k$ just as in Statement 6. Theorem 5 of Currie and Mol (*The undirected repetition threshold and undirected pattern avoidance*, *Theoret. Comput. Sci.* 866 (2021), 56–69, `arXiv:2006.07474`) supplies this hypothesis.

Thus for every $k \ge 4$, Statement 7 makes $\alpha_k$ a lower bound of $\mathcal{A}_k$, and no larger number is a lower bound since $\alpha_k < 2$ and $(\alpha_k,2] \subseteq \mathcal{A}_k$. Hence
$$
\mathrm{URT}(k) = \frac{k - 1}{k - 2} \qquad \text{for every integer } k \ge 4,
$$
completely resolving Conjecture 2 of Currie and Mol (2019) / Conjecture 1 of Currie and Mol (2021). $\square$

---

## Summary of computational component

The **only** finite computational step used inside the proof is the exact emptiness verification of (1) for $22 \le k \le 120$ in Lemma 3 ($152{,}460$ integer-bitmask intersections, checked inside Lean by kernel reduction in `UndirectedThreshold/Rows.lean` (`rows`) and `UndirectedThreshold/Correct.lean` (`finite_exclusion`) with no external certificate). Every other step that the results for $k \ge 22$ need — the predecessor gap table (Lemma 1), the reduction from $k \ge 121$ to $k - 6$ (Lemma 2), the anchor and reversal-exclusion lemmas (Lemma 4, and Lemma 5 for the words $w(\mathbf{b})$), the divisibility $h \mid d$ forced by equal clock readings and the $d = 1$ vs. $d \ge 2$ case split (Lemma 6), bit recovery and long-violation reduction (Lemmas 7–8), exact rational binary control counting and right-infinite extensions (Lemmas 9–10), and the uniform and asymptotic entropy bounds (Lemma 11) — is proved symbolically in Lean for all $k \ge 22$.

Lemmas 2, 5 and 6(1) say more than the Lean does. The rest of each is not needed later and is proved only in the written argument above:

- **Lemma 2:** `decrease` in `UndirectedThreshold/Reduce.lean` proves for $k \ge 121$ that if (1) has a witness for $k$ with some $a$, $\epsilon$ and $j$, then it has one for $k - 6$, where (1) is read with walks of at most eleven steps in place of $U_a$. Its statement does not say that $a$ and $\epsilon$ stay the same. Lean does not state the isomorphism $\phi$ either: `trim_gap` in `UndirectedThreshold/Shrink.lean` and `trim_trail` in `UndirectedThreshold/Reduce.lean` carry predecessor gaps and walks that keep clear of six deleted columns from $k$ to $k - 6$, in this direction only.
- **Lemma 5:** the lemma allows every exchange rule that leaves the registers $Z_z$ with $z \in H$ alone. `mobile_fixed` in `UndirectedThreshold/Encoder.lean` and `anchor` in `UndirectedThreshold/Mobile.lean` treat only the words $w(\mathbf{b})$, so Lean proves $B \mid p$ for ordinary matches of length $a \ge 12$ in these words only.
- **Lemma 6(1):** `clock_return`, `return_four` and `return_five` in `UndirectedThreshold/Cycles.lean` prove that equal readings at $(r, j_h)$ and $(r + dc, j_h)$ imply $h \mid d$. This is the direction that `clock_divides` in `UndirectedThreshold/Clocks.lean` uses. Lean does not prove the converse, that $h \mid d$ implies equal readings.
