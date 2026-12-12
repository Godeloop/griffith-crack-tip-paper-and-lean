# 经典前提与 Lean 命题的逐项核对

2026 年 12 月 12 日。这里区分两层证明。Lean 已检查下述命题推出全局比较与等号刻画的推论。本页解释经典理论如何给出各项前提，其中的文字推导仍由读者核对。

[主比较](Griffith/Classical.lean#L46)和[任意有界开集上的比较](Griffith/ResidualLength.lean#L11)各有六个显式参数，最后一个包含两条定理。只有[等号刚性](Griffith/Rigidity.lean#L78)另用第八项。它们都是定理的命题参数，项目没有把它们声明成公理。

| 编号 | Lean 中的命题 | 外部输入 | Lean 接着证明的内容 |
|---|---|---|---|
| 1 | [BonnetDavid](Griffith/ScalarBridge.lean#L228) | 标量 Mumford–Shah 裂尖的全局极小性 | 构造有效竞争者，扣除旧裂面，建立有限截断下的比较 |
| 2 | [HalfPlaneTrace](Griffith/ScalarField.lean#L43) | 半平面分部积分与上下迹差 | 验证平方根分支，确定实际跳量 |
| 3 | [HalfPlaneGreen](Griffith/ScalarField.lean#L61) | 有一个边界奇点的 Green 公式 | 计算法向导数、符号和混合能系数 |
| 4 | [PoissonFacts](Griffith/ScalarBridge.lean#L790) | 未截断的 Poisson 延拓的迹、能量与收缩性 | 构造截断，控制截断代价，通过强收敛得到一维估计 |
| 5 | [SobolevSlices](Griffith/SlicingBridge.lean#L182) | 局部 Sobolev 函数沿几乎所有平行线绝对连续 | 端点处理、过裂纹切片的积分、补集上应变的局部性 |
| 6 | [GeometryFacts.besicovitch_federer](Griffith/GeometryBridge.lean#L125) | 纯不可求长集几乎所有方向的投影零测 | 构造分解并处理几乎处处的投影 |
| 7 | [GeometryFacts.area](Griffith/GeometryBridge.lean#L125) | 可求长集的带重数面积公式 | 估计投影长度，等号时单独处理竖直方向 |
| 8 | [LameRegularity](Griffith/Rigidity.lean#L25) | 常系数齐次 Lamé 系统弱解的内点实解析性 | 解析延拓、位移相同、原裂纹包含关系与附加长度为零 |

## 1　标量定理的适用范围

[Bonnet 与 David，Astérisque 274 (2001)，第 1–3 页，特别是 (1.13)–(1.15)](https://www.numdam.org/item/AST_2001__274__R1_0.pdf#page=10) 的归一化是
$\int |\nabla u|^2+\mathcal H^1(K)$，裂尖是 $b\,\mathrm{Im}\sqrt z$，$b=\sqrt{2/\pi}$。原半直线的补集连通，原定理的分离条件自动满足。这里使用的外部结果只涉及标量位移。没有使用矢量 Griffith 裂尖的极小性或已知极小解的分类来推断它的逆命题。

[Competitor](Griffith/ScalarBridge.lean#L166) 要求在每个方框上位移和给定的两列标量偏导均平方可积，弱导数只在闭裂纹外测试。这个子类足以容纳形式化中构造的试函数。方框使用实数乘积空间的最大范数，长度经复平面中的欧氏距离计算。有限长度集的二维面积为零，故导数在裂纹上的取值无关。方框外及边界与标量参考对一致。在更大的圆盘内应用原定理，消去公共的外部贡献即可。方框边界有零面积，裂纹长度按相同集合抵消。

## 2–3　上下半平面的迹与 Green 公式

令 $F$ 满足 [HalfPlanePotential](Griffith/ScalarField.lean#L23)。它在上半平面全纯，可从上侧解析延拓过原点外的每个边界点，近原点有
$|F|\le C r^a,\ |F'|\le C r^{a-1}$，其中 $a>0$。令 $w$ 为上侧 $b\,\mathrm{Im}F$ 的奇反射。两条前提还明确要求局部 Dirichlet 密度可积。Lean 对平方根直接证明了这一点。

[Broken](Griffith/ScalarBridge.lean#L157) 用测试函数的分布恒等式记录上下两半平面的弱梯度和上迹减下迹 $J$。在半平面内部测试可以恢复普通弱导数。再用一般紧支测试，可恢复真实迹差，因为边界上任意光滑紧支函数均可延拓成平面上的光滑紧支测试。该定义无须指定函数在轴上的点值。

对 $w$ 先挖去半径 $\varepsilon$ 的半圆盘。对光滑测试，第一次分部积分的小半圆误差是 $O(\varepsilon^{a+1})$。对梯度作 Green 公式时误差是 $O(\varepsilon^a)$。令 $N$ 表示上侧沿正纵向的导数。上、下侧的外法向导数依次为 $-N$ 和 $N$。相加得到
$$
  \int_{\mathbb R^2}\nabla w\cdot d=-\int_{\mathbb R}N(t)J(t)\,dt .
$$
对紧支的分片 $H^1$ 测试，分别在两半平面作光滑逼近，并用固定截断控制支集。局部 $N=O(|t|^{a-1})$ 属于某个 $L^p$，$p>1$。若 $a<1$，取 $1<p<1/(1-a)$。一维 $H^{1/2}$ 迹在有界区间嵌入任意有限指数的 $L^q$，取共轭指数即可通过极限。内部积分由 Cauchy–Schwarz 控制。

平方根给出 $N(t)=b/(2\sqrt t)$ 对 $t>0$，负半轴上为零。若扰动跳量为 $2bh$，混合项为 $-2b^2\int_0^\infty h(t)/\sqrt t\,dt$。这些具体的分支、常数、符号及应用均在 Lean 中处理。一般迹和 Green 公式仍是按本项目的测试函数与坐标写出的前提。

## 4　Poisson 延拓的常数

[TraceData](Griffith/Scalar.lean#L35) 包含紧的本质支集、平方可积性、半阶差商能量可积性和奇异配对的可积性。设
$$
 Q(h)=\frac1{2\pi}\iint \frac{|h(t)-h(s)|^2}{|t-s|^2}\,ds\,dt .
$$
[poisson](Griffith/ScalarLimit.lean#L21) 在上半平面是 $bP_y*h$，下半平面取负反射，轴上取零。取 Fourier 相位 $e^{-it\rho}$。上半平面的乘子为 $b e^{-y|\rho|}$。故各水平层的 $L^2$ 范数至多是 $b\|h\|_2$，上下迹在 $L^2$ 中趋于 $\pm bh$。核在轴外光滑。两侧的迹与梯度给出 Broken 恒等式。

上侧两个偏导的模方相加，在频率 $\rho$ 处的因子为 $2b^2|\rho|^2 e^{-2y|\rho|}$。沿 $y>0$ 积分得到 $b^2|\rho|$，再用 Plancherel 得到单侧能量 $b^2 Q(h)$。两侧合计 $2b^2 Q(h)=4Q(h)/\pi$。这一推导可先对光滑函数做，再由密度或 Tonelli 通过极限。差商与 Fourier 的等式可由对平移差用 Plancherel 和 Tonelli 直接得到。项目另在 [gagliardo_fourier](Griffith/FourierBridge.lean#L914) 中形式化了**频域积分已知有限**的方向。把任意 TraceData 的 Poisson 延拓全部性质合在一起的命题仍是外部输入。

## 5　沿线的 Sobolev 性质

对每个固定方向，在闭集的开补集中取可数个闭包仍在域内的旋转矩形。局部 $H^1$ 的切片定理在每个矩形上给出几乎每条直线上的一维绝对连续代表和相应弱导数。重叠区由连续性和几乎处处相等拼接，任意避开闭集的紧线段可由有限个矩形覆盖。再取纵向分量即为 LocalACL。例外直线可以依赖方向。这里没有假设位移或完整梯度在裂纹附近有全域 $L^2$ 界，也没有预设跨裂纹的积分公式。

[LineLocality](Griffith/LineLocality.lean) 另用一维相等集的非聚点可数性，再由 Fubini 回到平面。三个方向的纵向应变决定对称应变，因而一般开集的边界即使有正面积也能消去相同的外部能量。

## 6–7　投影与面积公式

参见 [Lang，定理 10.8](https://people.math.ethz.ch/~lang/rect_notes.pdf#page=32) 和 [定理 8.3](https://people.math.ethz.ch/~lang/rect_notes.pdf#page=21)。曲线取全局 Lipschitz 映射在有界参数区间的像。一般参数子集上的 Lipschitz 映射可按坐标延拓，再用可数区间穷竭。因而本项目的纯不可求长性测试可以用于投影定理。

对可数条曲线覆盖的有限长 Borel 集，取近似切线的可测角代表 $\tau$，在例外集和集合外任意补值。投影的切向 Jacobian 是 $|\cos(\alpha-\tau)|$。面积公式对每个方向给出总重数积分。重数函数的超水平集可写为具有互异原像的 Borel 集的投影，故在 Lebesgue 完备化下可测。Lean 只用一个共同角函数满足各方向的积分等式，该条件本身不唯一决定逐点切向。关于原裂纹的竖直投影零测已另作直接证明。详见 [Fourier 与几何说明](FourierNotes.md)。

## 8　仅用于刚性的内点正则性

[WeakEquilibrium](Griffith/FirstVariation.lean#L22) 对开集内所有紧支光滑矢量测试要求混合项积分为零。混合项是 $2\mathbb A e(v):e(\varphi)$。在分布意义下这给出
$$
  \mu\Delta v+(\lambda+\mu)\nabla\operatorname{div}v=0 .
$$
取散度得 $(\lambda+2\mu)\Delta\operatorname{div}v=0$。又因 $\mu>0$，对原方程取拉普拉斯即得 $\Delta^2v=0$。标准内点椭圆正则性及双调和函数的解析性给出开集上的实解析代表。一般背景见 [Morrey 与 Nirenberg，1957](https://doi.org/10.1002/cpa.3160100204)。这是对常系数系统的一种应用形式。

本次形式化以这个一般的解析正则性结论为前提。Lean 从极小性构造固定裂纹的光滑扰动，证明一阶变分为零。之后用 Mathlib 的实解析恒等原理、可数条带覆盖及竖直切片恢复裂纹。论文正文从 Fourier 平衡余项转入分布方程的另一条推导未逐行复现。
