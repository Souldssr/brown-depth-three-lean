# Brown 全奇指标矩阵在深度三的秩

**研究草稿 · 2026 年 12 月修订 · 含 Lean 形式化附录**

下文证明所有权重的矩阵秩公式。第 3–6 节处理正偶指数投影的单射性。第 7 节把核与秩的计算归结为三条代数命题，附录 A 至 H 给出这三条命题及最终公式的 Lean 证明思路。本文不主张首证，也不假定 Tasaka 的同构猜想。

## 1　问题及证明路线

取有理向量空间 $`V=\bigoplus_{a\ge1}\mathbb{Q} e_a`$，赋权 $`\mathrm{wt}\thinspace e_a=2a+1`$。记 $`X_a(t)=t^{2a}`$，以此识别 $`V`$ 与正偶次单项式的张成空间。全文中 $`abc`$ 表示张量 $`e_a\otimes e_b\otimes e_c`$。因此这里的三元组 $`(a,b,c)`$ 对应文献中的 $`(2a+1,2b+1,2c+1)`$。

令 $`P\subset\Lambda^2 V\subset V^{\otimes2}`$ 为限制偶周期多项式空间。用 $`e_a e_b\leftrightarrow x^{2a}y^{2b}`$ 识别，该空间由反对称多项式 $`p`$ 组成，且满足

```math
p(x,y)+p(y-x,x)+p(-y,x-y)=0.
```

定义 $`O(t)=t^3/(1-t^2)`$ 和 $`S(t)=t^{12}/((1-t^4)(1-t^6))`$，分别为 $`V`$ 和 $`P`$ 按权重计的维数生成函数。

**定理。** 对文献 [1] 所用的 $`C_{N,3}=E^{(2)}_{N,3}E_{N,3}`$，用行向量作系数，成立

```math
\ker_{\mathrm{left}} C_{N,3}
=\big((V\otimes P)\oplus(P\otimes V)\big)_N .
\qquad (1)
```

下标 $`N`$ 表示总权重为 $`N`$ 的分量。特别地，

```math
\boxed{\displaystyle \sum_{N\ge0}\mathrm{rank}_{\mathbb{Q}} C_{N,3}\thinspace t^N
=O(t)^3-2O(t)S(t).}
\qquad (2)
```

这正是深度三的矩阵秩猜想。下文逐个固定权重证明。偶权重及 $`N\lt 9`$ 时矩阵为空。文献 [2] 已有相应上界。

证明分三步。

1. 对三重 Ihara 作用所得多项式，保留三个指数均为正偶数的项，得到矩阵的各行。
2. 证明在深度三线性化双洗牌多项式上，这一投影是单射。这里最重要的是从正偶指数恢复带零指数的项，再排除剩余的奇指数项。
3. 用张量分解消去非李部分，再由附录证明的维数公式、单射性与正合性计算核。

## 2　从矩阵到多项式

对 $`r=2,3`$， $`\pi_r`$ 表示仅保留每个变量次数均属于 $`\lbrace 2,4,6,\ldots\rbrace`$ 的单项式。定义线性映射 $`T_2,T_3`$，分别由下式在基上给定。

```math
L_{ab}(x,y)=T_2(ab)=X_a(x)X_b(y)+X_a(x-y)(X_b(x)-X_b(y)).
\qquad (3)
```

```math
\begin{aligned}
T_3(abc)(x,y,z)
={}&X_a(x)L_{bc}(y,z)\\[0pt]
&+X_a(x-y)(L_{bc}(x,z)-L_{bc}(y,z))\\[0pt]
&+X_a(y-z)(L_{bc}(x,y)-L_{bc}(x,z)).
\end{aligned}
\qquad (4)
```

**矩阵核对。** 定义
$`\beta(i;s,t)=\binom{2i}{2t}-\binom{2i}{2s}`$，约定越界二项式系数为零。以 $`ijk`$ 为行、 $`abc`$ 为列，在固定总权重下，文献 [1] 定义 2.2、2.3 给出

```math
\begin{aligned}
U_{ijk,abc}&=[i=a]\big([j=b]+\beta(j;b,c)\big),\\[0pt]
W_{ijk,abc}&=[i=a][j=b]+[k=c]\beta(i;a,b)+[j=a]\beta(i;b,c),\\[0pt]
C_{N,3}&=UW,
\end{aligned}
```

其中方括号为指示数。在 (3) 展开 $`(x-y)^{2i}`$，正偶次项的两个修正系数正好相减得到 $`\beta(i;s,t)`$。首个因子 $`U`$ 对应在最后两位应用 $`\pi_2 T_2`$，第二个因子 $`W`$ 对应把 (4) 右边的 $`L_{bc}`$ 换成单项式 $`X_b X_c`$ 并应用 $`\pi_3`$。

这里需要验证中间投影不改变最终结果。 $`L_{bc}`$ 总次为偶数，因此舍去的项只有两种。若某一变量次数为零，这一项是单变量函数，代入 (4) 后每项至多涉及两个变量。若两变量次数均为奇数，第一行仍有奇次，第二行的 $`z`$ 为奇次，第三行的 $`x`$ 为奇次。故所有舍去的项都不影响最终投影，得到

```math
\ker_{\mathrm{left}} C_{N,3}=(\ker(\pi_3 T_3))_N .
\qquad (5)
```

### 深度二的准备

有 $`\ker(\pi_2 T_2)=\ker T_2=P`$。事实上，若 $`L=T_2(q)`$，则由 (3)

```math
L(x,y)+L(y,x)=q(x,y)+q(y,x).
```

若 $`\pi_2 L=0`$，右边只含正偶次项，故 $`q`$ 反对称。于是 $`L`$ 也反对称，并有 $`L(0,y)=L(x,0)=0`$。又由 (3) 直接得到 $`L(x,y)+L(y-x,y)=0`$。现因 $`\pi_2L=0`$ 且总次为偶数， $`L`$ 在两个变量上分别为奇函数。因此 $`L(x+y,y)=-L(-x,y)=L(x,y)`$。特征零的多项式在 $`x`$ 上以 $`y`$ 为周期，只能与 $`x`$ 无关，从而 $`L=0`$。最后把反对称的 $`q`$ 代入 (3)， $`T_2(q)=0`$ 恰为第 1 节的周期多项式关系。

## 3　关键投影引理与换元

**投影引理。** 设 $`f\in\mathbb{Q}[x,y,z]`$ 为总次 $`2d\gt 0`$ 的齐次多项式。设 $`f`$ 和

```math
f^\sharp(a,b,c)=f(a,a+b,a+b+c)
```

均满足下列两个等式，其中 $`g`$ 表示二者之一。

```math
g(x,y,z)=g(z,y,x),\qquad
g(x,y,z)+g(y,z,x)+g(z,x,y)=0 .
\qquad (6)
```

则 $`\pi_3 f=0`$ 蕴含 $`f=0`$。

上述等式正是深度三线性化双洗牌多项式所需的两组对称。事实上，长度三的洗牌方程为
$`g(x,y,z)+g(y,x,z)+g(y,z,x)=0`$。与把 $`(x,y,z)`$ 换成 $`(z,y,x)`$ 的方程相减得到反序对称，代回就得到循环和为零。

**换元。** 定义两个多项式 $`H,G`$，满足

```math
\begin{aligned}
f(x,y,z)&=H(y,x-z,x+z-y),\\[0pt]
G(u,v,w)&=H\left(\frac{u+v}{2},\frac{u-v}{2},w\right),\\[0pt]
f(x,y,z)&=G(x+y-z,-x+y+z,x-y+z).
\end{aligned}
\qquad (7)
```

两个线性换元均可逆。以下三条对 $`H,G`$ 都成立。

- 每个变量分别为偶函数。
- 交换前两个变量不变。
- 三次循环置换的和为零。

事实上， $`f`$ 的反序对称给出 $`H`$ 关于第二变量的偶性。于是
$`f^\sharp(a,b,c)=H(a+b,b+c,c+a)`$。由 $`(a,b,c)\mapsto(a+b,b+c,c+a)`$ 可逆及 $`f^\sharp`$ 的两个对称条件， $`H`$ 关于前两变量对称且循环和为零。所以 $`H`$ 关于第一变量也为偶函数，总次数为偶数又推出第三变量偶性。从 (7) 看出，交换 $`u,v`$ 只改变 $`H`$ 第二个参数的符号，改变 $`v`$ 的符号则互换 $`H`$ 前两个参数。故 $`G`$ 也关于前两变量对称，并且每个变量分别为偶。最后，
$`G(u,v,w)=f((u+w)/2,(u+v)/2,(v+w)/2)`$，所以 $`f`$ 的循环和为零给出 $`G`$ 的循环和为零。

## 4　从正偶指数恢复零指数边界

记 $`E`$ 为 $`f`$ 的所有变量分别取偶部的结果，**这一次保留零次项**。设

```math
A(x,y)=f(0,x,y)=H(x,y,y-x),\qquad
B(x,y)=\tfrac12\big(A(x,y)+A(x,-y)\big).
```

$`A`$ 对称且同时取负号不变，故 $`B`$ 为 $`A`$ 的全偶部，亦对称。由 (6) 有 $`f(x,0,y)=-2A(x,y)`$。另一方面 $`f(x,0,0)=f(0,x,0)`$，因为按 (7) 二者同为 $`H(0,x,x)`$，所以 $`f`$ 在各坐标轴上为零。

若 $`\pi_3 f=0`$，则 $`E`$ 的每个非零单项式恰有一个指数为零，因而

```math
E(x,y,z)=B(x,y)+B(y,z)-2B(x,z).
\qquad (8)
```

下面先证明恒等式 (9)。这一步不依赖于 $`\pi_3f=0`$。

```math
E(x,y,x)+E(y,x,y)=2B(x,y).
\qquad (9)
```

第一，令 $`D(x,y)=f(x,y,-x)`$。由 $`H`$ 的对称性和循环和，

```math
D(x,y)=H(y,2x,y)=-\tfrac12 H(y,y,2x)=-\tfrac12G(2y,0,2x).
```

所以 $`D(x,y)+D(y,x)=G(2x,2y,0)/2`$。又

```math
\begin{aligned}
-2B(x,y)=E(x,0,y)
&=\tfrac12\big(H(0,x-y,x+y)+H(0,x+y,x-y)\big)\\[0pt]
&=-\tfrac12 H(x-y,x+y,0)=-\tfrac12 G(2x,2y,0).
\end{aligned}
```

故 $`D(x,y)+D(y,x)=2B(x,y)`$。

第二，由 $`G`$ 的循环和得

```math
f(x,y,x)=G(y,y,2x-y)=-2G(y,2x-y,y)=-2A(-x,y-x).
```

而 $`H`$ 的循环和恰好给出

```math
A(-x,y-x)+A(-y,x-y)+A(x,y)=0.
```

记 $`M(x,y)=\tfrac12(A(-x,y-x)+A(-x,-y-x))`$。对上式关于 $`x,y`$ 分别取偶部，得到
$`M(x,y)+M(y,x)=-B(x,y)`$。这里使用了 $`A(-u,-v)=A(u,v)`$。

在 $`E(x,y,x)`$ 的符号平均中，两种可能分别是首尾同号和首尾异号。 $`D`$ 在 $`y`$ 上是偶函数，因此

```math
E(x,y,x)=-M(x,y)+\tfrac12 D(x,y).
```

加上交换 $`x,y`$ 的式子即得 (9)。对比 (8) 与 (9)，

```math
4B(x,y)-2B(x,x)-2B(y,y)=2B(x,y).
```

取 $`y=x`$ 得 $`B(x,x)=0`$，再代回得 $`B=0`$。由 (8)， $`E=0`$。这一步解释了为何可以从仅含正偶指数的投影过渡到完整偶部。

## 5　四变量消失引理

**引理。** 设 $`R(t_1,t_2,t_3,t_4)`$ 为复系数多项式，每个变量均以偶次出现。假设每个单项式至少缺少一个变量，并且在 $`t_1+t_2+t_3+t_4=0`$ 上 $`R`$ 恒为零。则 $`R=0`$。

**证明。** 由各变量的偶性，八个互不相伴的线性多项式
$`t_1\pm t_2\pm t_3\pm t_4`$ 都整除 $`R`$，故它们的乘积 $`\Delta`$ 也整除 $`R`$。令

```math
T=t_1t_2t_3t_4,\qquad
J=\sum_i t_i^4-2\sum_{i \lt j}t_i^2t_j^2.
```

把八个因子按负号个数的奇偶性分成两组，分别相乘得 $`J+8T`$ 与 $`J-8T`$。所以

```math
R=\Delta Q,\qquad \Delta=J^2-64T^2 .
\qquad (10)
```

在四维单位圆环面 $`|t_i|=1`$ 上，设

```math
u=\frac{t_1t_2}{t_3t_4},\qquad
v=\frac{t_1t_3}{t_2t_4},\qquad
w=\frac{t_1t_4}{t_2t_3}.
```

令 $`a=\Re u,b=\Re v,c=\Re w`$。四项 $`t_i^4/T`$ 分别为
$`uvw,u\bar v\bar w,\bar u v\bar w,\bar u\bar v w`$，其实部之和为 $`4abc`$。六项 $`t_i^2t_j^2/T`$ 则成三对共轭，故

```math
\Re(J/T)=4(abc-a-b-c).
```

当 $`a,b,c\in[-1,1]`$，有 $`2+abc-a-b-c=(1-a)(1-b)+(1-c)(1-ab)\ge0`$。再同时改换三个符号即得另一个方向，故 $`|\Re(J/T)|\le8`$。从而

```math
\Re(\Delta/T^2)=(\Re(J/T))^2-(\Im(J/T))^2-64\le0 .
\qquad (11)
```

这里还可推出一个重要的严格性条件。若 (11) 等号成立，则 $`\Im(J/T)=0`$ 且 $`\Re(J/T)=\pm 8`$，所以 $`\Delta=0`$。

取正整数 $`m`$，严格大于 $`R`$ 和 $`T^2Q`$ 在每个变量上的次数。记 $`\mu_m`$ 为全部 $`m`$ 次单位根。由于 $`R`$ 的每个单项式至少缺少一个变量， $`T^2Q`$ 的每个单项式却包含全部四个变量，两边的任何两个单项式在某个变量上的次数都不同，且差的绝对值小于 $`m`$。用 $`\sum_{\zeta\in\mu_m}\zeta^k=0`$（ $`m\nmid k`$），得

```math
0=\Re\sum_{\mathbf{t}\in\mu_m^4} R\thinspace \overline{T^2Q}
=\sum_{\mathbf{t}\in\mu_m^4}\Re(\Delta/T^2)|Q|^2 .
\qquad (12)
```

右端每项都非正，故每项都为零。在每个格点上，或者 $`Q=0`$，或者由上述严格性条件有 $`\Delta=0`$，两者都给出 $`R=0`$。因 $`R`$ 在任一变量上的次数均小于 $`m`$，对四个变量依次应用一元多项式的零点定理即得 $`R=0`$。引理得证。

## 6　完成投影引理

设

```math
u=x+y-z,\quad v=-x+y+z,\quad w=x-y+z,\quad t=-x-y-z .
```

这些点遍历 $`u+v+w+t=0`$ 的整个超平面。定义

```math
R(u,v,w,t)=G(u,v,w)+G(u,v,t)+G(w,t,u)+G(w,t,v).
\qquad (13)
```

因总次数为偶数，计算 $`E`$ 时只须平均原式和分别改变两变量符号的三种情形。逐一代入 (7)，利用 $`G`$ 前两变量对称，所得之和正是 (13)，即 $`R=4E`$ 在该超平面上成立。第 4 节给出 $`E=0`$。 $`R`$ 满足第 5 节的全部假设，故它在四个独立变量上恒为零。

先把 $`G`$ 降为二元问题。令 $`P_0(s,t)=G(s,0,t)`$。由 (13) 取 $`(u,v,w,t)=(s,0,t,0)`$ 得
$`P_0(s,t)+P_0(t,s)+P_0(s,0)+P_0(t,0)=0`$。
记 $`\lambda(s)=P_0(s,0)`$。因此
$`K(s,t)=P_0(s,t)+\lambda(t)`$ 反对称，且关于每个变量分别为偶。又由 (13) 取后两变量为零，得到
$`2G(u,v,0)+G(0,0,u)+G(0,0,v)=0`$。取 $`v=0`$ 可知 $`G(0,0,u)=-2\lambda(u)`$，因为 $`d\gt 0`$。故 $`G(u,v,0)=\lambda(u)+\lambda(v)`$。

最后在 (13) 取 $`t=0`$，得到 $`G(u,v,w)=-\lambda(u)-\lambda(v)-P_0(w,u)-P_0(w,v)`$。代入 $`K`$ 的定义并用反对称性，即得

```math
G(u,v,w)=K(u,w)+K(v,w).
\qquad (14)
```

于是 $`H(x,y,z)=K(x+y,z)+K(x-y,z)`$。在 $`H`$ 的循环和中取 $`z=0`$，利用 $`K`$ 的反对称性消去另四项，得到
$`K(x+y,0)+K(x-y,0)=0`$。再取 $`y=0`$ 得 $`K(x,0)=0`$。

写 $`K(s,t)=\sum_{j=0}^d k_j s^{2(d-j)}t^{2j}`$，令 $`q_j=(2j)!(2d-2j)!\thinspace k_j`$。有 $`q_0=q_d=0`$，且 $`q_{d-j}=-q_j`$。对 $`a+b+c=d`$，比较 $`H`$ 的循环和中 $`x^{2a}y^{2b}z^{2c}`$ 的系数，并乘以 $`(2a)!(2b)!(2c)!/2`$，得到

```math
q_a+q_b+q_c=0.
```

因此 $`q_{a+b}=q_a+q_b`$（当 $`a+b\le d`$），故 $`q_j=jq_1`$。由 $`q_d=0`$ 及 $`d\gt 0`$ 得 $`q_1=0`$。从而 $`K=0`$，由 (14)、(7) 得 $`f=0`$。投影引理证毕。

## 7　把引理用于整个矩阵

令 $`\delta:V^{\otimes3}\to V\otimes V^{\otimes2}`$ 为

```math
\delta(abc)=e_a\otimes bc+e_b\otimes ac+e_c\otimes ab .
```

将 $`V`$ 的第一个因子视为变量 $`x`$ 的多项式。对 $`F=T_3(r)`$ 有

```math
F(x,y,z)+F(y,x,z)+F(y,z,x)
=((1\otimes T_2)\delta r)(x,y,z).
\qquad (15)
```

只需对 $`r=abc`$ 验证。由 (4)，带 $`X_a(x-y)`$ 和 $`X_a(x-z)`$ 的项分别相消。其余项用
$`L_{bc}(s,t)+L_{bc}(t,s)=X_b(s)X_c(t)+X_c(s)X_b(t)`$ 合并，恰得
$`X_a(x)L_{bc}(y,z)+X_b(x)L_{ac}(y,z)+X_c(x)L_{ab}(y,z)`$。

设 $`r\in\ker(\pi_3 T_3)`$。在 (15) 两边应用 $`\pi_3`$。第一因子本来只含正偶次项，故 $`\delta r\in V\otimes\ker(\pi_2T_2)=V\otimes P`$。把 $`V\otimes V^{\otimes2}`$ 与 $`V^{\otimes3}`$ 自然识别，令 $`s=\delta r`$。因 $`\delta(abc-acb)=abc-acb`$ 且 $`P`$ 反对称， $`\delta`$ 在 $`V\otimes P`$ 上为恒等，且由 (4) 可知 $`T_3(s)=0`$。于是

```math
r=s+\ell,\qquad
s\in V\otimes P,\quad \ell\in\ker\delta,\quad T_3(r)=T_3(\ell).
\qquad (16)
```

这里 $`\ker\delta=\mathrm{Lie}_3(V)`$。一方面，直接展开得 $`\delta([a,[b,c]])=0`$，方括号为张量代数中的交换子。另一方面， $`\delta\ell=0`$ 意味着系数满足 (6) 的反序和循环条件（对三个指标置换，重复指标照算）。故将映射 $`abc\mapsto[a,[b,c]]`$ 线性作用在 $`\ell`$ 上得到 $`3\ell`$，证明了反向包含。

下面直接验证 $`T_3(\ell)`$ 满足两组洗牌方程。令 $`(\mathcal{U} F)(x,y,z)=F(x,y,z)+F(y,x,z)+F(y,z,x)`$，由 (3)、(4) 还得到

```math
(\mathcal{U}(F^\sharp))(x,y,z)
=(\mathcal{U} F)(x,y,y+z),\qquad F=T_3(r).
\qquad (16a)
```

对基张量展开左边，按 $`X_a(x),X_a(y),X_a(z)`$ 三项收集。第一项的系数为 $`L_{bc}(y,y+z)`$。对其余两项，用
$`L_{bc}(u,u+v)+L_{bc}(v,u+v)=X_b(u)X_c(v)+X_b(v)X_c(u)`$
分别合并（由 (3) 可直接相加）。三项之和为
$`X_a(x)L_{bc}(y,y+z)+X_b(x)L_{ac}(y,y+z)+X_c(x)L_{ab}(y,y+z)`$。对 $`r=\ell`$，由 (15) 及 $`\delta\ell=0`$，两组洗牌和都为零。因此 $`T_3(\ell)`$ 满足投影引理的全部条件。它的投影为零，故 $`T_3(\ell)=0`$。结合 (16) 得到 $`\ker(\pi_3T_3)=\ker T_3`$。

### 与已知的三重 Ihara 括号核对

按 [3] 的式 (6.3)、(6.4)， $`T_3([a,[b,c]])=\lbrace X_a,\lbrace X_b,X_c\rbrace \rbrace`$。为核对约定，令 $`J_{bc}=L_{bc}-L_{cb}`$。外层括号的第一项就是 (4) 中把 $`L_{bc}`$ 换成 $`J_{bc}`$。第二项为

```math
T_3(bca)-T_3(cba)
=J_{bc}(x,y)X_a(z)+J_{bc}(y-x,z-x)\big(X_a(x)-X_a(z)\big).
\qquad (17)
```

可将 (3)、(4) 展开直接验证。(17) 正是 $`J_{bc}\thinspace \underline{\circ}\thinspace  X_a`$，因为 (3) 给出
$`J_{bc}(y-z,x-z)=-J_{bc}(y-x,z-x)`$。这避免了对一般多项式的 Ihara 作用作结合律假设。

至此， $`T_3`$ 限制在 $`\ker\delta`$ 上就是文献 [3] 的三重 Ihara 括号映射。

### 核与维数

这里只需 [3] 式 (7.4)、(7.7)、(7.10) 中与维数及核有关的三条结论。令 $`j(v\otimes p)=[v,p]`$。在每个权重 $`N`$，附录 A 至 G 将直接证明

```math
\begin{aligned}
\dim(V\otimes P)_N &=[t^N]O(t)S(t),\\[0pt]
j\colon (V\otimes P)_N &\longrightarrow \mathrm{Lie}_3(V)_N\quad(\ker j=0),\\[0pt]
\ker\big(T_3|_{\mathrm{Lie}_3(V)_N}\big)&=j\big((V\otimes P)_N\big).
\end{aligned}
\qquad (18)
```

因此 $`\ell\in[V,P]`$。反过来， $`V\otimes P`$ 和 $`[V,P]`$ 均被 $`T_3`$ 消去。因 $`\delta`$ 在第一项上为恒等、在第二项上为零，和为直和。由 $`[v,p]=v\otimes p-p\otimes v`$ 得

```math
\ker(\pi_3T_3)=\ker T_3
=(V\otimes P)\oplus[V,P]=(V\otimes P)+(P\otimes V).
```

最后一项中的和也为直和。事实上由 (18) 的单射性， $`[V,P]`$ 与 $`P\otimes V`$ 逐权重等维，换掉这一项没有改变和空间的维数。结合 (5) 即得 (1)。全张量空间的生成函数为 $`O^3`$，两份核各为 $`OS`$，相减得到 (2)。证毕。

**逐权重的等价写法。** 若 $`N=2n+9`$ 且 $`n\ge0`$，则 (2) 等价于

```math
\mathrm{rank}_{\mathbb{Q}} C_{2n+9,3}
=\binom{n+2}{2}-2\left|\lbrace (b,c)\in\mathbb{Z}_{\ge0}^2\mid 2b+3c+3\le n\rbrace\right|.
\qquad (19)
```

事实上， $`O^3`$ 的相应系数为三个非负整数之和为 $`n`$ 的有序解数。 $`OS`$ 的相应系数为 $`a+2b+3c+3=n`$ 的非负整数解数，每对 $`(b,c)`$ 唯一决定 $`a`$。例如 $`N=15`$ 时为 $`10-2=8`$， $`N=39`$ 时为 $`136-38=98`$。

## 8　文献定位与适用范围

1. [C. Dietze、C. Manai、C. Nöbel、F. Wagner，*Totally odd depth-graded multiple zeta values and period polynomials*](https://arxiv.org/pdf/1708.07210#page=2)，猜想 1.2 与[定义 2.2、2.3](https://arxiv.org/pdf/1708.07210#page=5)。修订版同时说明了早期单射性论证的问题。
2. [K. Tasaka，*Note on totally odd multiple zeta values*](https://www.math.okayama-u.ac.jp/mjou/mjou64/_05_tasaka.pdf#page=3)，2022 年，猜想 1.1 和定理 1.2。定理给出逐项上界，第三页明确讨论了深度三等号。
3. [F. Brown，*Depth-graded motivic multiple zeta values*，Compositio Mathematica](https://www.cambridge.org/core/journals/compositio-mathematica/article/depthgraded-motivic-multiple-zeta-values/9409F07DDAF8C4F82F4A71700035B321)，§§6–7，特别是式 (7.4)、(7.8)、(7.10)。[便于定位的预印本第 21 页](https://arxiv.org/pdf/1301.3053#page=21)。
4. [J. Li，*The depth structure of motivic multiple zeta values*](https://arxiv.org/pdf/1710.06135#page=23)，§7.2，给出深度三全奇生成性与该秩等式的等价关系。该文的命题 7.4 以猜想 7.3 为前提，本文没有使用这个前提。
5. [V. Ilin、K. Ono，*Ternary polynomial relations and periods of cusp forms*](https://arxiv.org/abs/2610.19309)，2026 年预印本。该文的三元支撑定理也可推出所需的单射性。附录 B 直接使用单位圆上的估计，Lean 项目只依赖 mathlib。

**范围。** 结论是深度三、所有权重、在有理数域上的矩阵秩。证明没有将深度三结果外推到深度四或任意深度，也没有通过证明一个单向蕴含的结论来反推 Tasaka 的同构猜想。一般性证明见上文，有限算例只用于核对符号及定义。文献查新和数学正确性需要分别审查。

**复核材料。** 附录给出形式化所用的代数论证。同目录的 [复验说明](README.md) 记录源码、依赖、命令和验证范围。

## A　三个前提如何同时得到

现在证明 (18)。我们只需确定三重作用在李分量上的核，不需要计算整个线性化双洗牌空间。固定 $`N=2n+9`$，置 $`d=n+3`$。记

```math
\begin{aligned}
P_n&=(V\otimes P)_N,&
L_n&=\ker\delta\big|_{(V^{\otimes3})_N},\\[0pt]
Y_n&=T_3\big|_{L_n},&
I_n&=\ker Y_n,\qquad
D_n=[t^N]O(t)S(t).
\end{aligned}
```

这里 $`D_n`$ 是 (19) 中的格点数。设 $`\rho(abc)=bca`$，令 $`j=(1-\rho)|_{P_n}`$。目标是证明 $`\dim P_n=D_n`$、 $`j`$ 单射、 $`I_n=j(P_n)`$。我们的证明将得到

```math
D_n\le\dim P_n=\dim j(P_n)\le\dim I_n\le D_n.
\qquad (20)
```

**包含关系。** 若 $`r\in P_n`$，它在末两位反对称。展开交换子可知 $`j(r)`$ 等于把 $`abc\mapsto[a,[b,c]]`$ 作用于 $`r/2`$，所以 $`j(r)\in L_n`$。记 $`F_r=(1\otimes T_2)(r)`$。由 (17) 逐项相加，

```math
\begin{aligned}
T_3(\rho r)(x,y,z)
={}&F_r(z,x,y)+F_r(x,y-x,z-x)\\[0pt]
&+F_r(z,y-z,x-z).
\end{aligned}
```

因 $`F_r=0`$ 且 $`T_3(r)=0`$，得 $`j(P_n)\subseteq I_n`$。

**两种计数。** 对非负整数 $`m`$，记 $`A_m,B_m`$ 分别为 $`a+b+c=m`$ 的非负整数解中满足 $`a\le b`$、满足 $`a\le b\le c`$ 的解数。按 $`a+b`$ 或最小值 $`a`$ 分类，

```math
A_m=\sum_{i=0}^m(\lfloor i/2\rfloor+1),\qquad
B_m=\sum_{i=0}^{\lfloor m/3\rfloor}(\lfloor(m-3i)/2\rfloor+1).
```

在总和为 $`n`$ 的零起点指标上，对首尾反序不变的系数阵列有 $`A_n`$ 维。 $`\delta`$ 在此空间上等于三项循环和，像是全部 $`B_n`$ 维的对称阵列，因为它在对称阵列上等于乘以 3。由第 7 节的反序关系， $`\ker\delta`$ 已包含在此空间中，故 $`\dim L_n=A_n-B_n`$。

由 $`B_{n+3}=D_{n+3}+\lfloor(n+3)/2\rfloor+1`$ 和 $`D_{n+3}=B_n`$，将 $`A_{n+3}`$ 的末三项分开可得

```math
\dim L_n-D_n=A_{n+3}-2B_{n+3}.
\qquad (21)
```

因此最右侧的不等式等价于 $`\mathrm{rank}\thinspace Y_n\ge A_d-2B_d`$。

## B　单位圆上的两次周期展开

**括号单射性。** 设 $`r\in P_n`$ 且 $`j(r)=0`$，令 $`f`$ 为对应的三元多项式。因 $`\rho r=r`$， $`f`$ 具有循环对称性。末两位反对称因而也给出前两位反对称。把末两位的周期关系移至前两位，利用每个变量的偶性与反对称性，得到

```math
f(x,y,z)=f(x-y,y,z)+f(x,x-y,z).
\qquad (21a)
```

**最大模估计。** $`f`$ 的全部指数都是正偶数，故 $`f=x^2y^2z^2g`$，其中 $`g`$ 仍为多项式。取 $`M`$ 为三个变量都在单位圆上时 $`|f|`$ 的最大值。此时 $`|f|=|g|`$，所以对 $`g`$ 逐变量应用最大模原理，得到

```math
|f(a,b,c)|\le |a|^2|b|^2|c|^2 M\qquad (|a|,|b|,|c|\le1).
\qquad (21b)
```

**单位圆几何。** 在一个最大点 $`(x,y,z)`$，允许循环置换和分别变号。写 $`A=\Re(x\bar y)`$、 $`B=\Re(y\bar z)`$、 $`C=\Re(x\bar z)`$。先让 $`|A|`$ 最大，再调节 $`x,z`$ 的符号，使 $`0\le A\le 1`$ 且 $`B\le C`$。这些变换保持 $`f`$ 的值。三个单位向量在实二维平面中的 Gram 行列式为零，即

```math
1+2ABC=A^2+B^2+C^2.
```

故 $`1\le 3A^2+2A^3`$，即 $`(2A-1)(A+1)^2\ge0`$，于是 $`A\ge 1/2`$。置 $`d=C-B`$。同一个恒等式给出

```math
\big(d-(1-A)(1+2A)\big)(d+1-A)
=2(1-A)(A-C)(A+B)\ge0.
```

若 $`A\lt 1`$，第二个因子为正。若 $`A=1`$，已有 $`d\ge0`$。两种情形均得 $`d\ge(1-A)(1+2A)`$。记 $`u=x-y`$、 $`s=|u|^2=2-2A`$、 $`v=u-z`$。所以

```math
0\le s\le1,\qquad |v|^2=1+s-2d\le (1-s)^2.
\qquad (21c)
```

![单位圆上的两次作差](Circle.svg)

**两次估计。** 若 $`M\gt 0`$，用 (21a)、(21b) 一次，得 $`M\le 2sM`$，即 $`s\ge1/2`$。再用循环对称性，将右端两项分别写成 $`f(z,u,y)`$、 $`f(u,z,x)`$。对各项再用一次 (21a)，得到

```math
f(x,y,z)=f(-v,u,y)+f(z,-v,y)+f(v,z,x)+f(u,v,x).
```

由 (21c)，这些参数的模均不超过 1。用 (21b) 逐项估计并除以 $`M`$，得到

```math
1\le 2(1+s)|v|^2\le 2(1-s)(1-s^2)\le 3/4.
```

矛盾，故 $`M=0`$。多项式在单位圆的三重直积上为零，由零点定理逐变量可知 $`f=0`$。不同指标对应不同单项式，故 $`r=0`$，从而 $`j`$ 单射。

**周期空间下界。** 先限制到末两位反对称的张量，维数为 $`\binom{n+2}2-A_n`$。固定首位，令末两位的正半指数之和为 $`k`$，于是 $`2\le k\le n+2`$。该组的像由 $`J_{bc}=L_{bc}-L_{cb}`$ 的线性组合给出。记此组合为 $`g`$，它是 $`2k`$ 次齐次式，且

```math
g(y,x)=-g(x,y),\qquad g(y-x,y)=-g(x,y).
```

令 $`p(t)=g(t,1)`$。它的有理根在 $`t\mapsto 1-t`$ 和非零时的 $`t\mapsto1/t`$ 下封闭。 $`1,1/2`$ 是根，因而 $`0,1,1/2,2,-1`$ 都是根。

再检测 $`3,4,\ldots,m+2`$，其中 $`m=\lfloor k/3\rfloor`$。每个检测点 $`t`$ 若为根，就产生六个根。先取

```math
t\gt 2,\qquad 1-1/t\in(1/2,1),\qquad (1-1/t)^{-1}\in(1,2),
```

再对三者分别作 $`u\mapsto1-u`$。区间互不相交，每个变换都单射，故若所有检测值为零，至少有 $`6m+5\gt 2k`$ 个互异根。于是 $`p=0`$，由齐次性和反对称性得 $`g=0`$。各检测值都是有理线性泛函，总数为 $`\sum_{k=2}^{n+2}\lfloor k/3\rfloor`$。因此

```math
\dim P_n\ge\binom{n+2}2-A_n-\sum_{k=2}^{n+2}\lfloor k/3\rfloor=D_n.
```

末式在 $`n=0,1,2`$ 直接成立。由 $`D_{n+3}=B_n`$，两边从 $`n`$ 到 $`n+3`$ 的增量均为 $`\lfloor n/2\rfloor+1`$。

## C　用对偶空间估计三重括号的秩

现在证明 (21) 所需的下界。记 $`\mathcal{A}`$ 为次数 $`2d`$、每个变量均为偶、前两位对称的有理齐次多项式空间。记 $`\mathcal{B}`$ 为其中对三个变量完全对称的子空间。这里允许零次项，所以两者维数分别为 $`A_d,B_d`$。引入两种可逆换元

```math
\begin{aligned}
 e(p)(x,y,z)&=p(y,x-z,x-y+z),\\[0pt]
 v(p)(x,y,z)&=p(x+y-z,-x+y+z,x-y+z).
\end{aligned}
\qquad (22)
```

设 $`q=e(p)`$，其中 $`p\in\mathcal{A}`$。直接代入可得

```math
q(x,y,z)=q(-x,-y,-z)=q(z,y,x)=q(y-x,z-x,-x).
\qquad (23)
```

反过来，满足 (23) 的 $`q`$ 经 $`e^{-1}`$ 还原后属于 $`\mathcal{A}`$。事实上

```math
e^{-1}(q)(x,y,z)=q\big((x+y+z)/2,x,(x-y+z)/2\big).
```

反序给出第二位的偶性，旋转两次再同时变号和反序给出 $`q(y-x,y,y-z)=q(x,y,z)`$，进而得到第三位偶性。第一位偶性由同时变号得到。最后一次旋转与变号给出前两位对称。

**线性泛函。** 用 $`\alpha,\beta,\gamma`$ 作为 (6) 中 $`f^\sharp`$ 的自变量。对每个 $`q`$，线性选取一个有理线性泛函 $`\lambda_q`$，使得

```math
\lambda_q\big((x\alpha+y\beta+z\gamma)^{2d}\big)=q(x,y,z).
\qquad (24)
```

具体地，对 $`\alpha^i\beta^j\gamma^k`$ 取 $`q`$ 中 $`x^iy^jz^k`$ 的系数除以多项式系数 $`(2d)!/(i!j!k!)`$。单项式线性无关，可将这些坐标泛函一次性延拓至所有复值函数的有理向量空间，故 (24) 成立。

这给出映射 $`\mathcal{A}\to(\mathrm{im}\thinspace Y_n)^*`$，把 $`p`$ 送到 $`F\mapsto\lambda_{e(p)}(F^\sharp)`$。附录 D 至 G 将证明，如果此泛函在 $`\mathrm{im}\thinspace Y_n`$ 上为零，则有

```math
q=v(a)+e(b),\qquad a,b\in\mathcal{B}.
\qquad (25)
```

由于 $`e`$ 单射，映射的核至多有 $`2B_d`$ 维。这里无需断言 (25) 的分解唯一。于是 $`\mathrm{rank}\thinspace Y_n\ge A_d-2B_d`$，这就足以完成 (20)。

## D　交错求和与符号平均

设 $`\lambda_q`$ 在全部 $`F^\sharp`$ 上为零，其中 $`F\in\mathrm{im}\thinspace Y_n`$。对三元函数 $`w`$，记 $`\eta=-\alpha-\beta-\gamma`$，定义

```math
\begin{aligned}
Bw(\alpha,\beta,\gamma)
 &=\sum_{(u,v)}\big(w(\alpha,u,v)-w(\alpha,v,u)\big),\\[0pt]
Tw(\alpha,\beta,\gamma)
 &=\sum_{\mathrm{cyc}}\big(w(\alpha,\beta,\gamma)-w(\alpha,\gamma,\eta)\big).
\end{aligned}
```

第一行的 $`(u,v)`$ 依次为 $`(\beta,\gamma),(\gamma,-\beta-\gamma),(-\beta-\gamma,\beta)`$。第二行对 $`(\alpha,\beta,\gamma,\eta)`$ 作四次循环置换。

若 $`w=X_i(\alpha)X_j(\beta)X_k(\gamma)`$， $`i,j,k\ge1`$ 且 $`i+j+k=d`$，则 $`Bw=-X_i(\alpha)J_{jk}(\beta,\beta+\gamma)`$。由 (3) 可得

```math
J_{jk}(u,v)=J_{jk}(v,v-u)=J_{jk}(u-v,u),\qquad
J_{jk}(v-u,v)=-J_{jk}(u,v).
```

将这三式用于四次循环置换并展开 (4)、(17)，得到 $`TBw=(T_3([i,[j,k]]))^\sharp`$。若 $`w`$ 是任一指数为零的单项式，结论改为 $`TBw=0`$。末两位有零指数时 $`B`$ 内部相消，首位为零时 $`T`$ 的两组循环和相同。

令 $`w=(x\alpha+y\beta+z\gamma)^{2d}`$。由 (23)、(24) 可得 $`\lambda_q(Tw)=4(q(x,y,z)-q(x,z,y))`$。事实上，旋转一格把系数变成 $`(-z,x-z,y-z)`$，跳过第二个变量则得到 $`(x-z,-z,y-z)`$，分别与 $`(x,y,z)`$、 $`(x,z,y)`$ 在 (23) 下等价。于是

```math
\begin{aligned}
\lambda_q(TBw)&=8E_q(x,y,z),\\[0pt]
E_q(x,y,z)&=\sum_{(u,v)}\big(q(x,u,v)-q(x,v,u)\big),
\end{aligned}
```

此处取 $`(u,v)=(y,z),(z-y,-y),(-z,y-z)`$。系数 8 来自四次旋转和交错配对。

置 $`D(x,y,z)=E_q(x,y,z)+E_q(-x,y,z)`$。对 $`w`$ 独立改变 $`x,y`$ 的符号求和，余下的三指数均为偶数，因为总次为偶数。将上述两种情形分别用于展开式中的每个单项式，就有 $`D(x,-y,z)=-D(x,y,z)`$。又按上式重排，

```math
D(x,y+z,z)=D(x,-z,y)=-D(x,z,y)=D(x,y,z).
```

因此 $`D`$ 关于 $`y`$ 是有周期的多项式，必与 $`y`$ 无关。再用奇性得 $`D=0`$。

## E　两条差分交换关系

以下用 $`D=0`$ 推出 (25)。先记

```math
\begin{aligned}
 h(x,y,z)&=q(x,y,z)-q(y-x,y,z),\\[0pt]
 F(x,y,z)&=h(x,z,y)-h(x,z-y,-y).
\end{aligned}
```

由 (23) 和 $`q(y-x,y,y-z)=q(x,y,z)`$ 有

```math
\begin{aligned}
 h(y-x,y,z)&=h(x,y,y-z)=-h(x,y,z),\\[0pt]
 h(x,y,z)&=h(z,y,x)=h(-x,-y,-z).
\end{aligned}
\qquad (26)
```

核心在于下列两个等式，它们分别允许交换同一变量上的两个差分、不同变量上的两个差分。

```math
\begin{aligned}
 F(x,y,z)-F(x+z,y,z)&=F(x,z,y)-F(x+y,z,y),\\[0pt]
 F(x,y,z)-F(x,y,z+y)&=F(z,y,x)-F(z,y,x+y).
\end{aligned}
\qquad (27)
```

为核对符号，写 $`H(x,y,z)=h(x,y,z)-F(x,y,z)`$。由 $`q(y-x,y,z)=q(-x,-y,z-y)`$ 直接得到

```math
D(x,y,z)=H(x,y,z)+H(-x,y,z).
```

把 (27) 第一行的右端移到左端，展开 $`F`$。用 (26) 得

```math
\begin{aligned}
 h(x+z,z,y)&=-h(-x,z,y),\\[0pt]
 h(u,y-z,-z)&=-h(-u,z-y,-y),\\[0pt]
 h(x+z,z-y,-y)&=h(x+y,y-z,-z).
\end{aligned}
```

连同第一式中互换 $`y,z`$ 的版本，这把差化成 $`-D(x,y,z)`$，因而为零。第二行还需用到

```math
h(x,z-y,-y)=h(z,x+y,y)+h(y,z-x,-x).
\qquad (28)
```

它只涉及 (23) 的对称变换。具体地，相消的三对项分别为

```math
\begin{aligned}
q(x,z-y,-y)&=q(z,x+y,y),\\[0pt]
q(z-y-x,z-y,-y)&=q(z-x-y,z-x,-x),\\[0pt]
q(x+y-z,x+y,y)&=q(y,z-x,-x).
\end{aligned}
```

将 (28) 和把 $`y`$ 换成 $`-y`$ 的版本代入 (27) 第二行的两边之差，再用 (26) 的反序对称，结果为 $`-D(y,x,z)=0`$。

## F　从差分恢复反射关系

先说明两个基本事实。若一个多项式满足 $`g(x+y,y,z)=g(x,y,z)`$，则 $`g`$ 与 $`x`$ 无关。固定 $`y\ne0`$ 和 $`z`$，在 $`x=0,y,2y,\dots`$ 上应用零点定理即可。再以多项式恒等性补上 $`y=0`$。

其次，因 $`F(x,0,z)=0`$，存在同次齐次多项式 $`p`$ 满足

```math
p(x,y,z)-p(x+y,y,z)=F(x,y,z),\qquad p(0,y,z)=0.
\qquad (29)
```

事实上，对 $`x^ay^bz^c`$ 且 $`b\ge1`$，先取 $`-x^{a+1}y^{b-1}z^c/(a+1)`$。其差分为目标单项式加上 $`x`$ 次数更低且仍被 $`y`$ 整除的项，按 $`a`$ 归纳即可。最后减去 $`x=0`$ 时的值。

**第一步。** 有

```math
p(x,y,z)-p(z-x,y,z)=h(x,z,y).
\qquad (30)
```

记两边之差为 $`R(x,y,z)`$。用 (29) 分别计算 $`x`$ 和 $`z-x-y`$ 处的差分，得到

```math
\begin{aligned}
R(x+y,y,z)-R(x,y,z)
={}&-F(x,y,z)-F(z-x-y,y,z)\\[0pt]
 &-h(x+y,z,y)+h(x,z,y).
\end{aligned}
```

由 (26)，

```math
F(z-x-y,y,z)=-h(x+y,z,y)+h(x,z-y,-y).
```

代回并展开 $`F(x,y,z)`$，右端为零。于是 $`R`$ 与 $`x`$ 无关，而 $`x\mapsto z-x`$ 又使其变号，故 $`R=0`$。

在 (30) 中把 $`x`$ 换成 $`x-y`$，再用 (29)，得

```math
p(x,y,z)-p(y+z-x,y,z)=h(x-y,z-y,-y).
\qquad (31)
```

**第二步。** 证明 $`p(x,y,z)=p(x,z,y)`$。由 (26)，(31) 右边等于 $`h(x-z,y-z,-z)`$。令 $`g(x,y,z)=p(x,y,z)-p(x,z,y)`$，便有 $`g(y+z-x,y,z)=g(x,y,z)`$。设

```math
f(x,y,z)=g(x,y,z)-g(x+z,y,z).
```

由 (27) 第一行和 (29) 直接得到 $`f(x+y,y,z)=f(x,y,z)`$，故 $`f`$ 与 $`x`$ 无关。另一方面，由刚得到的反射关系， $`f(y-x,y,z)=-f(x,y,z)`$。故 $`f=0`$，这次对 $`g`$ 使用周期 $`z`$，再由 $`g(0,y,z)=0`$ 得 $`g=0`$。

## G　构造全对称多项式并完成分解

**第三步。** 令 $`g(x,y,z)=p(x,y,z)-p(z,y,x)`$。由 (27) 第二行及 (29)，差 $`g(x,y,z)-g(x,y,z+y)`$ 与 $`x`$ 无关。于是 $`g(x,y,z)-g(0,y,z)`$ 以 $`y`$ 为周期，因而与 $`z`$ 无关。取 $`z=0`$ 并利用归一化，得到

```math
p(x,y,z)+p(z,y,0)=p(z,y,x)+p(x,y,0).
\qquad (32)
```

现在定义

```math
s(x,y,z)=p(x,y,z)+p(z,y,0)+p(y,0,0).
```

式 (32) 表明 $`s`$ 在反序下不变。把 (32) 用于 $`(z,0,y)`$，并使用 $`p`$ 的末两位对称性，得到 $`s`$ 在末两位互换下也不变。因此 $`s`$ 全对称。由 (30) 中互换 $`y,z`$ 的式子，

```math
s(x,y,z)-s(y-x,y,z)=h(x,y,z).
\qquad (33)
```

**第四步。** 由 (26)、(33) 和全对称性，有 $`s(y-x,y,y-z)=s(x,y,z)`$。又因总次数为偶数， $`s`$ 在同时变号下不变。因此

```math
s(y-x,z-x,-x)=s(x-y,x,x-z)=s(y,x,z)=s(x,y,z).
```

这说明 $`s`$ 也满足 (23)。令 $`a=v^{-1}(s)`$， $`b=e^{-1}(q-s)`$，则二者都为 $`2d`$ 次齐次式。还需核对各自的对称性。

```math
\begin{aligned}
a(x,y,z)&=s\big((x+z)/2,(x+y)/2,(y+z)/2\big)\\[0pt]
&=e^{-1}(s)\big((x+y)/2,(x-y)/2,z\big).
\end{aligned}
```

第一行给出末两位对称，第二行由 $`e^{-1}(s)\in\mathcal{A}`$ 给出分别偶性与首两位对称。故 $`a\in\mathcal{B}`$。同理 $`b\in\mathcal{A}`$。由 (33) 和 $`h`$ 的定义， $`q-s`$ 在 $`x\mapsto y-x`$ 下不变，故 $`b(x,y,z)=b(x,-z,-y)=b(x,z,y)`$，即 $`b\in\mathcal{B}`$。

这就证明了 (25)。由附录 C 的维数估计及 (21) 得 $`\dim I_n\le D_n`$。现在 (20) 各处都取等，且 $`j(P_n)\subseteq I_n`$ 为等维包含，所以 $`j(P_n)=I_n`$。由第 7 节的直和分解，(1)、(2)、(19) 同时成立。

## H　从 Lean 定理核对到原猜想

**索引与系数。** 在权重 $`N`$ 下，Lean 用 OddTriple 表示三个至少为 3 的奇整数，要求三者之和为 $`N`$。若 $`N`$ 为偶数或小于 9，索引集为空，秩为零。若 $`N=2n+9`$，用双射

```math
(a,b,c)\longmapsto(2a+3,2b+3,2c+3),\qquad a+b+c=n
```

对矩阵同时改排行、列。原始二项式修正项在奇数指标下化为第 2 节的 $`\beta`$，需要注意两个索引约定之间有一步平移。

项目还用有理系数的三元多项式直接定义了两个因子。第一个因子保留首位单项式并在末两位实施 (3)。第二个因子对单项式实施 (4) 所用的插入。读出三元次数 $`(m_1-1,m_2-1,m_3-1)`$ 的系数，便得到文献 [1] 的矩阵元。Lean 逐项证明它们与二项式公式相等，随后按原次序相乘。

**Brown 原文的行顺序。** 文献 [3] 式 (11.2) 用三个正整数 $`i,j,k`$ 之和 $`M`$ 编号，对应权重 $`2M+3`$。记该矩阵为 $`C^{\mathrm{Br}}_M`$。原文以 $`X_k`$ 作为最外层，先算完整的嵌套作用，再取系数。对任意两个和为 $`M`$ 的正整数三元组，Lean 证明

```math
(C^{\mathrm{Br}}_M)_{ijk,abc}=[x^{2a}y^{2b}z^{2c}]T_3(kji)
=(C_{2M+3,3})_{kji,abc}.
```

右端沿用第 2 节的半指数记法。只需把每个行指标的首尾互换，列指标保持不变，因此两种定义的秩相同。

**形式幂级数。** 令 $`E(f)=\sum_{n\ge0}f(n)t^{2n}`$。在 $`\mathbb{Q}[[t]]`$ 中，每个定常项为 1 的分母都可逆。由递推式逐项比较，有

```math
\begin{aligned}
E\left(n\mapsto\binom{n+2}{2}\right)&=(1-t^2)^{-3},\\[0pt]
E(n\mapsto\lfloor n/2\rfloor+1)&=(1-t^2)^{-1}(1-t^4)^{-1},\\[0pt]
E(D)&=t^6 E(B)
  =\frac{t^6}{(1-t^2)(1-t^4)(1-t^6)}.
\end{aligned}
```

故将 (19) 两边乘以 $`t^{2n+9}`$ 并对所有 $`n\ge0`$ 求和，得到

```math
\sum_{N\ge0}\mathrm{rank}_{\mathbb{Q}}C_{N,3}\thinspace t^N
=\left(\frac{t^3}{1-t^2}\right)^3
 -2\frac{t^3}{1-t^2}\frac{t^{12}}{(1-t^4)(1-t^6)}.
```

最后在 $`\mathbb{Q}[[t]][[y]]`$ 中，将分母和逆元相乘并比较 $`y^0`$ 至 $`y^3`$ 项，即得

```math
\sum_{M\ge0}\mathrm{rank}_{\mathbb{Q}}C^{\mathrm{Br}}_M\thinspace t^{2M+3}
=[y^3]\frac{1}{1-O(t)y+S(t)y^2}=O(t)^3-2O(t)S(t).
```

**复验入口。** BrownComplete.lean 汇总三个结论、核分解、秩公式和上式。BrownAudit.lean 核对类型和公理依赖。复验命令与输出见 README.md 和 verification.txt。
