# Table 1 in the proof for twelve squares

[Illustrated version · 日本語 / English](strip.html) · [Table 1](../paper/squares.pdf#page=10) · [Lemma 8](../paper/squares.pdf#page=8) · [Formal source](../src/StripCore.lean)

Choose one row and read across. Each of the four numbers opens the corresponding application of `Flat.sq` in `src/StripCore.lean`. Each pair of disjoint slides can be made in either order. After basing these two paths along the snake, their products agree.

In the upper strip the bottom row stays full. In the lower strip the top row stays full and the strip is reflected left to right. A half-turn reverses a downward slide. The turned versions therefore start at the far corner of the commuting square and reverse both moves.

表の行から、上側・下側の帯とその半回転で使うLeanの行に移れます。下側の帯は左右反転して移します。半回転では下向きの2手が上向きになるので、元の2手を終えた盤から逆向きに読みます。

| Row in print | Equation | Upper | Upper, turned | Lower | Lower, turned |
| ---: | :--- | ---: | ---: | ---: | ---: |
| [1](../paper/squares.tex#L551) | ha = bh | [1554](../src/StripCore.lean#L1554) | [1583](../src/StripCore.lean#L1583) | [1612](../src/StripCore.lean#L1612) | [1641](../src/StripCore.lean#L1641) |
| [2](../paper/squares.tex#L552) | ia = bi | [1555](../src/StripCore.lean#L1555) | [1584](../src/StripCore.lean#L1584) | [1613](../src/StripCore.lean#L1613) | [1642](../src/StripCore.lean#L1642) |
| [3](../paper/squares.tex#L553) | ih = mi | [1556](../src/StripCore.lean#L1556) | [1585](../src/StripCore.lean#L1585) | [1614](../src/StripCore.lean#L1614) | [1643](../src/StripCore.lean#L1643) |
| [4](../paper/squares.tex#L554) | ib = ci | [1557](../src/StripCore.lean#L1557) | [1586](../src/StripCore.lean#L1586) | [1615](../src/StripCore.lean#L1615) | [1644](../src/StripCore.lean#L1644) |
| [5](../paper/squares.tex#L555) | jh = mj | [1558](../src/StripCore.lean#L1558) | [1587](../src/StripCore.lean#L1587) | [1616](../src/StripCore.lean#L1616) | [1645](../src/StripCore.lean#L1645) |
| [6](../paper/squares.tex#L556) | jb = cj | [1559](../src/StripCore.lean#L1559) | [1588](../src/StripCore.lean#L1588) | [1617](../src/StripCore.lean#L1617) | [1646](../src/StripCore.lean#L1646) |
| [7](../paper/squares.tex#L557) | jm = pj | [1560](../src/StripCore.lean#L1560) | [1589](../src/StripCore.lean#L1589) | [1618](../src/StripCore.lean#L1618) | [1647](../src/StripCore.lean#L1647) |
| [8](../paper/squares.tex#L558) | km = pk | [1561](../src/StripCore.lean#L1561) | [1590](../src/StripCore.lean#L1590) | [1619](../src/StripCore.lean#L1619) | [1648](../src/StripCore.lean#L1648) |
| [9](../paper/squares.tex#L559) | mb = cm | [1562](../src/StripCore.lean#L1562) | [1591](../src/StripCore.lean#L1591) | [1620](../src/StripCore.lean#L1620) | [1649](../src/StripCore.lean#L1649) |
| [10](../paper/squares.tex#L560) | kj = ok | [1563](../src/StripCore.lean#L1563) | [1592](../src/StripCore.lean#L1592) | [1621](../src/StripCore.lean#L1621) | [1650](../src/StripCore.lean#L1650) |
| [11](../paper/squares.tex#L561) | mm′ = m′m | [1564](../src/StripCore.lean#L1564) | [1593](../src/StripCore.lean#L1593) | [1622](../src/StripCore.lean#L1622) | [1651](../src/StripCore.lean#L1651) |
| [12](../paper/squares.tex#L562) | cc′ = c′c | [1565](../src/StripCore.lean#L1565) | [1594](../src/StripCore.lean#L1594) | [1623](../src/StripCore.lean#L1623) | [1652](../src/StripCore.lean#L1652) |
| [13](../paper/squares.tex#L563) | cm′ = m′c | [1566](../src/StripCore.lean#L1566) | [1595](../src/StripCore.lean#L1595) | [1624](../src/StripCore.lean#L1624) | [1653](../src/StripCore.lean#L1653) |
| [14](../paper/squares.tex#L564) | ph′ = h′p | [1567](../src/StripCore.lean#L1567) | [1596](../src/StripCore.lean#L1596) | [1625](../src/StripCore.lean#L1625) | [1654](../src/StripCore.lean#L1654) |
| [15](../paper/squares.tex#L565) | k = jc′ | [1568](../src/StripCore.lean#L1568) | [1597](../src/StripCore.lean#L1597) | [1626](../src/StripCore.lean#L1626) | [1655](../src/StripCore.lean#L1655) |
| [16](../paper/squares.tex#L566) | ℓ = kb′ | [1569](../src/StripCore.lean#L1569) | [1598](../src/StripCore.lean#L1598) | [1627](../src/StripCore.lean#L1627) | [1656](../src/StripCore.lean#L1656) |
| [17](../paper/squares.tex#L567) | n′j = io′ | [1570](../src/StripCore.lean#L1570) | [1599](../src/StripCore.lean#L1599) | [1628](../src/StripCore.lean#L1628) | [1657](../src/StripCore.lean#L1657) |
| [18](../paper/squares.tex#L568) | n′m = bo′ | [1571](../src/StripCore.lean#L1571) | [1600](../src/StripCore.lean#L1600) | [1629](../src/StripCore.lean#L1629) | [1658](../src/StripCore.lean#L1658) |
| [19](../paper/squares.tex#L569) | m′j = in′ | [1572](../src/StripCore.lean#L1572) | [1601](../src/StripCore.lean#L1601) | [1630](../src/StripCore.lean#L1630) | [1659](../src/StripCore.lean#L1659) |
| [20](../paper/squares.tex#L570) | m′n = mn′ | [1573](../src/StripCore.lean#L1573) | [1602](../src/StripCore.lean#L1602) | [1631](../src/StripCore.lean#L1631) | [1660](../src/StripCore.lean#L1660) |
| [21](../paper/squares.tex#L571) | i′n = mj′ | [1574](../src/StripCore.lean#L1574) | [1603](../src/StripCore.lean#L1603) | [1632](../src/StripCore.lean#L1632) | [1661](../src/StripCore.lean#L1661) |
| [22](../paper/squares.tex#L572) | i′j = ij′ | [1575](../src/StripCore.lean#L1575) | [1604](../src/StripCore.lean#L1604) | [1633](../src/StripCore.lean#L1633) | [1662](../src/StripCore.lean#L1662) |
| [23](../paper/squares.tex#L573) | h′k = ji′ | [1576](../src/StripCore.lean#L1576) | [1605](../src/StripCore.lean#L1605) | [1634](../src/StripCore.lean#L1634) | [1663](../src/StripCore.lean#L1663) |
| [24](../paper/squares.tex#L574) | i′p = cj′ | [1577](../src/StripCore.lean#L1577) | [1606](../src/StripCore.lean#L1606) | [1635](../src/StripCore.lean#L1635) | [1664](../src/StripCore.lean#L1664) |
| [25](../paper/squares.tex#L575) | j′j = ik′ | [1578](../src/StripCore.lean#L1578) | [1607](../src/StripCore.lean#L1607) | [1636](../src/StripCore.lean#L1636) | [1665](../src/StripCore.lean#L1665) |
| [26](../paper/squares.tex#L576) | j′i = hk′ | [1579](../src/StripCore.lean#L1579) | [1608](../src/StripCore.lean#L1608) | [1637](../src/StripCore.lean#L1637) | [1666](../src/StripCore.lean#L1666) |

## Reading the numbers

The command `h.sq m i j a b c d` checks the equality of two products. The number `m` is the sum of 2 raised to the occupied site numbers. The slides start at `i` and `j`, respectively. Their targets are four sites farther down in row order. The product on the left uses codes `a,b` and the right uses `c,d`. An order-preserving slide gets code zero. Otherwise the code is 256 times the row gap (0, 1, 2) plus 16 times the old rank plus the new rank.

In row 17 of the upper strip, `h.sq 64359 0 6 21 311 327 20` gives the two products `j(o′)⁻¹` and `(n′)⁻¹i`. Multiplying on the left by `n′` and on the right by `o′` gives `n′j = io′`.

## Sixteen commutations at the ends

The two displayed masks in a row below specify the occupancies in the paper and in `Flat.twoHalves`. Four differ. In each of those four rows both witnesses have been checked separately and give identical gap and rank data. Lemma 8 identifies the based slides.

下の表の最後の4行で、論文とLeanは動かさない駒の位置が違います。どちらも合法で、2通りの順序で得た順位と段の番号が一致します。補題8により同じ群の関係式を与えます。

| Paper (m, i, j) | Lean (m, i, j) | Codes in both | Source line |
| --- | --- | --- | ---: |
| 53214 1 9 | 53214 1 9 | 21 652 652 21 | [1672](../src/StripCore.lean#L1672) |
| 40926 1 10 | 40926 1 10 | 21 667 667 21 | [1673](../src/StripCore.lean#L1673) |
| 16350 1 10 | 16350 1 10 | 21 666 666 21 | [1674](../src/StripCore.lean#L1674) |
| 48606 1 10 | 48606 1 10 | 21 650 650 21 | [1675](../src/StripCore.lean#L1675) |
| 53181 2 9 | 53181 2 9 | 36 652 652 36 | [1676](../src/StripCore.lean#L1676) |
| 40893 2 10 | 40893 2 10 | 36 667 667 36 | [1677](../src/StripCore.lean#L1677) |
| 16317 2 10 | 16317 2 10 | 36 666 666 36 | [1678](../src/StripCore.lean#L1678) |
| 48573 2 10 | 48573 2 10 | 36 650 650 36 | [1679](../src/StripCore.lean#L1679) |
| 53055 2 9 | 53055 2 9 | 52 652 652 52 | [1680](../src/StripCore.lean#L1680) |
| 40767 2 10 | 40767 2 10 | 52 667 667 52 | [1681](../src/StripCore.lean#L1681) |
| 16191 2 10 | 16191 2 10 | 52 666 666 52 | [1682](../src/StripCore.lean#L1682) |
| 48447 2 10 | 48447 2 10 | 52 650 650 52 | [1683](../src/StripCore.lean#L1683) |
| 53151 2 9 | 12223 2 8 | 53 652 652 53 | [1684](../src/StripCore.lean#L1684) |
| 40863 2 10 | 8127 2 9 | 53 667 667 53 | [1685](../src/StripCore.lean#L1685) |
| 16287 2 10 | 15807 2 10 | 53 666 666 53 | [1686](../src/StripCore.lean#L1686) |
| 48543 2 10 | 48319 2 10 | 53 650 650 53 | [1687](../src/StripCore.lean#L1687) |

## The last three descents

For the three relations connecting the strips, see `Flat.bridges` in these lines.

- [1692](../src/StripCore.lean#L1692) checks `30647 2 7 52 313 329 0`.
- [1693](../src/StripCore.lean#L1693) checks `29631 2 7 53 329 345 52`.
- [1696](../src/StripCore.lean#L1696) checks `14327 7 10 330 666 0 329`.

## Reproduce

Run `python -I -B questions/strip_table.py` in the first-report directory. The script reads the printed TeX rows, recomputes the two paths from occupied sites, identifies the displayed relations up to cyclic permutation and inversion of their relators, and checks the 123 applications against the Lean text. It also compares these links and the interactive input with the recomputed data. The group-theoretic consequences are justified separately in the paper and in Lean.
