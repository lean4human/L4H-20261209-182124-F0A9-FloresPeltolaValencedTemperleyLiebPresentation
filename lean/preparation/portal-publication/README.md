# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Flores–Peltola’s presentation conjecture for a family of valenced Temperley–Lieb algebras

## Original statement

    Let $q\in\mathbb C^\times$, let $m\ge 0$ be an integer, and take positive integers $k_1,\ldots,k_{m+1}$ with $\max_j k_j<\bar{\mathfrak p}(q)$. Set
    $$
    \varsigma=(k_1,1,1,k_2,1,1,\ldots,k_m,1,1,k_{m+1})=(s_1,\ldots,s_d),
    \qquad d=3m+1 .
    $$
    Thus two entries of size one separate successive $k_j$. Write $\nu=-q-q^{-1}$, $n=\sum_{i=1}^d s_i$, and $P_\varsigma$ for the composite Jones–Wenzl projector in $\mathrm{TL}_n(\nu)$.
    
    Let $A_\varsigma(\lambda,\mu)$ be the unital associative complex algebra on $u_1,\ldots,u_{d-1}$ with the following defining relations. The indices $i,j$ for generators range from $1$ to $d-1$.
    
    $$
    \begin{aligned}
    u_i u_j u_i &= u_i && (|i-j|=1,\ s_i=s_{i+1}=1),\\
    u_i u_{i+1}u_i-u_{i+1}u_i u_{i+1}
      &=\lambda_{s_{i+1}}(u_i-u_{i+1}) && (1\le i\le d-2,\ s_i=s_{i+2}=1),\\
    u_i^2 &= \mu_{\max(s_i,s_{i+1})}u_i && (1\le i<d),\\
    u_i u_j &= u_j u_i && (|i-j|>1).
    \end{aligned}
    $$
    
    For every $s\in\{1,k_1,\ldots,k_{m+1}\}$ use
    $$
    \mu_s=-\frac{[s+1]_q}{[s]_q},\qquad \lambda_s=\frac{1}{[s]_q^2}.
    $$
    Is $A_\varsigma(\lambda,\mu)$ always isomorphic as a unital complex algebra to the Jones–Wenzl diagram algebra
    $$
    \mathrm{JW}_\varsigma(\nu)=P_\varsigma\mathrm{TL}_n(\nu)P_\varsigma
    $$
    with unit $P_\varsigma$?

## Source or original work

    Steven M. Flores and Eveliina Peltola, Generators, projectors, and the Jones-Wenzl algebra, arXiv:1811.12364v2 (11 December 2018). §1.D, p. 9, (1.48)–(1.54), paragraph beginning “We expect that if max ς ...”.

## Definitions and assumptions

    Set $\bar{\mathfrak p}(q)=\infty$ for $q=\pm1$ or when $q^2$ has infinite multiplicative order. In every other case $\bar{\mathfrak p}(q)$ is the multiplicative order of $q^2$. For $a\ge1$ the quantum integer is $[a]_q=\sum_{j=0}^{a-1}q^{a-1-2j}$, with $[0]_q=0$. This convention includes $q=\pm1$. The denominators $[s]_q$ in the specified parameters are nonzero under the size bound. The numerator $[s+1]_q$ may be zero.
    
    The ordinary complex Temperley–Lieb algebra $\mathrm{TL}_n(\nu)$ has generators $U_1,\ldots,U_{n-1}$ with the defining relations $U_i^2=\nu U_i$, $U_iU_jU_i=U_i$ for $|i-j|=1$, and $U_iU_j=U_jU_i$ for $|i-j|>1$. The embedded projector of size $s$ at offset $b$ starts from $P_1^{[b]}=1$. Its recursion for $1\le a<s$ is
    $$
    P_{a+1}^{[b]}=P_a^{[b]}+\frac{[a]_q}{[a+1]_q}P_a^{[b]}U_{b+a}P_a^{[b]} .
    $$
    The composite $P_\varsigma$ is the product of the embedded projectors of sizes $s_i$ at offsets $b_i=\sum_{j<i}s_j$. The empty insertion case $m=0$ gives $\varsigma=(k_1)$ and a presentation with no generators.
