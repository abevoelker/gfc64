# The gem ships a copy of the Postgres version, because a gem can only package
# files from its own folder. Needs no database.
RSpec.describe "sql/gfc64_postgres.sql" do
  it "is the same file as postgres/gfc64_postgres.sql (run `rake sql` after changing that)" do
    shipped = File.binread(File.expand_path("../sql/gfc64_postgres.sql", __dir__))
    source = File.binread(File.expand_path("../../postgres/gfc64_postgres.sql", __dir__))
    expect(shipped == source).to be(true), "the copies differ: edit postgres/gfc64_postgres.sql, then run `rake sql`"
  end
end
